#!/usr/bin/env python3
"""Futoshiki solver: cell-level MRV search over bitmask domains.

Input (stdin): T, then per puzzle "N K" (4 <= N <= 8), N rows of givens
(0 = empty), then K rows "r1 c1 r2 c2" meaning grid[r1][c1] < grid[r2][c2].
Each puzzle has a unique Latin-square solution.  Output is N rows per
puzzle, integers separated by single spaces, no blank lines.

If stdin is empty, every /input/*.in file (sorted) is solved into the
matching /output/<name>.out file instead.

Method:
  * Each cell carries a domain bitmask; bit (v - 1) set means value v is
    still possible.  Givens start as singletons.
  * Inequality chains give a [lo, hi] bound per cell by longest-path
    relaxation (givens pinned); the initial domains are pruned to those
    bounds.
  * Propagation runs to a fixed point: singleton cells eliminate their
    value from row/column peers (work queue), inequality arcs trim both
    endpoints, and hidden singles in each row/column are placed.
  * Search branches on the smallest domain larger than one (MRV),
    breaking ties toward the cell involved in the most inequalities,
    copying the domain list per branch.
  * Row/column structure (peers, units) is cached per N for the batch.
"""

import glob
import os
import sys

# N -> (peers, units); peers[i] lists the cells sharing a row/column with
# cell i, units lists every row and column as a tuple of cell indices.
_STRUCTURE_CACHE = {}


def _structure(n):
    cached = _STRUCTURE_CACHE.get(n)
    if cached is not None:
        return cached
    peers = []
    for r in range(n):
        for c in range(n):
            cell_peers = [r * n + other for other in range(n) if other != c]
            cell_peers.extend(other * n + c for other in range(n) if other != r)
            peers.append(tuple(cell_peers))
    units = []
    for r in range(n):
        units.append(tuple(r * n + c for c in range(n)))
    for c in range(n):
        units.append(tuple(r * n + c for r in range(n)))
    cached = (tuple(peers), tuple(units))
    _STRUCTURE_CACHE[n] = cached
    return cached


def _initial_domains(n, givens, constraints):
    """Domain per cell, pruned by inequality-chain [lo, hi] bounds.

    For a < b: lo[b] >= lo[a] + 1 and hi[a] <= hi[b] - 1.  Relaxing these
    rules to a fixed point gives the longest-path bounds of the DAG.
    Givens start pinned (lo == hi == value), so bounds also flow out of
    given cells into their neighbours.
    """
    lo = [1] * (n * n)
    hi = [n] * (n * n)
    for cell, value in enumerate(givens):
        if value:
            lo[cell] = value
            hi[cell] = value
    for _ in range(n * n):
        changed = False
        for smaller, bigger in constraints:
            if lo[bigger] < lo[smaller] + 1:
                lo[bigger] = lo[smaller] + 1
                changed = True
            if hi[smaller] > hi[bigger] - 1:
                hi[smaller] = hi[bigger] - 1
                changed = True
        if not changed:
            break
    domains = []
    for cell in range(n * n):
        mask = 0
        for value in range(lo[cell], hi[cell] + 1):
            if 1 <= value <= n:
                mask |= 1 << (value - 1)
        if givens[cell]:
            mask &= 1 << (givens[cell] - 1)
        domains.append(mask)
    return domains


def _propagate(domains, n, peers, units, constraints):
    """Propagate constraints to a fixed point; False on contradiction.

    Mutates `domains` in place.  An empty domain anywhere is a failure.
    """
    while True:
        # (1) Singleton elimination: a fixed cell removes its value from
        # every peer.  Newly fixed peers join the queue.
        queue = [
            cell for cell, mask in enumerate(domains)
            if mask and not mask & (mask - 1)
        ]
        if any(mask == 0 for mask in domains):
            return False
        index = 0
        while index < len(queue):
            cell = queue[index]
            index += 1
            bit = domains[cell]
            if not bit:
                return False
            if bit & (bit - 1):
                continue  # no longer a singleton; nothing to eliminate
            for peer in peers[cell]:
                if domains[peer] & bit:
                    if domains[peer] == bit:
                        return False  # two peers fixed to the same value
                    domains[peer] &= ~bit
                    if domains[peer] == 0:
                        return False
                    if not domains[peer] & (domains[peer] - 1):
                        queue.append(peer)

        changed = False

        # (2) Inequality arcs: for a < b, a keeps only values below the
        # largest value left in b, and b keeps only values above the
        # smallest value left in a.
        for smaller, bigger in constraints:
            small_mask = domains[smaller]
            big_mask = domains[bigger]
            if not small_mask or not big_mask:
                return False
            max_big = big_mask.bit_length()  # highest set bit -> its value
            min_small = (small_mask & -small_mask).bit_length()
            new_small = small_mask & ((1 << (max_big - 1)) - 1)
            new_big = big_mask & ~((1 << min_small) - 1)
            if not new_small or not new_big:
                return False
            if new_small != small_mask:
                domains[smaller] = new_small
                changed = True
            if new_big != big_mask:
                domains[bigger] = new_big
                changed = True

        # (3) Hidden singles: a value that fits in exactly one cell of a
        # row/column must go there.  Two hidden singles in one unit
        # targeting the same cell with different values is a contradiction.
        for unit in units:
            placements = {}
            for value in range(1, n + 1):
                bit = 1 << (value - 1)
                place = -1
                count = 0
                for cell in unit:
                    if domains[cell] & bit:
                        place = cell
                        count += 1
                        if count > 1:
                            break
                if count == 0:
                    return False  # value has nowhere to go in this unit
                if count == 1 and domains[place] != bit:
                    if place in placements:
                        return False
                    placements[place] = bit
            for cell, bit in placements.items():
                domains[cell] = bit
                changed = True

        if not changed:
            return True


def _search(domains, n, peers, units, constraints, degree):
    """Recursive MRV search; returns solved domains or None."""
    if not _propagate(domains, n, peers, units, constraints):
        return None
    best_cell = -1
    best_size = n + 1
    best_degree = -1
    for cell, mask in enumerate(domains):
        size = mask.bit_count()
        if size > 1 and (
            size < best_size
            or (size == best_size and degree[cell] > best_degree)
        ):
            best_cell = cell
            best_size = size
            best_degree = degree[cell]
    if best_cell < 0:
        return domains  # every cell is a singleton: solved
    remaining = domains[best_cell]
    while remaining:
        bit = remaining & -remaining
        remaining ^= bit
        branch = domains[:]
        branch[best_cell] = bit
        solved = _search(branch, n, peers, units, constraints, degree)
        if solved is not None:
            return solved
    return None


def solve_puzzle(n, givens, constraints):
    """Return the solved grid as a flat list of N*N values."""
    peers, units = _structure(n)
    degree = [0] * (n * n)
    for smaller, bigger in constraints:
        degree[smaller] += 1
        degree[bigger] += 1
    domains = _initial_domains(n, givens, constraints)
    solved = _search(domains, n, peers, units, constraints, degree)
    if solved is None:
        # Puzzles are guaranteed a unique solution; this is unreachable
        # for valid input.  Fall back to the givens rather than crash.
        return list(givens)
    # A singleton domain's value is the position of its only set bit.
    return [mask.bit_length() for mask in solved]


def solve_batch(data):
    """Solve every puzzle in `data` (bytes) and return the output text."""
    numbers = list(map(int, data.split()))
    if not numbers:
        return ""
    pos = 0
    total = numbers[pos]
    pos += 1
    out_lines = []
    for _ in range(total):
        n = numbers[pos]
        k = numbers[pos + 1]
        pos += 2
        givens = numbers[pos:pos + n * n]
        pos += n * n
        constraints = []
        for _ in range(k):
            r1, c1, r2, c2 = numbers[pos:pos + 4]
            pos += 4
            constraints.append((r1 * n + c1, r2 * n + c2))
        solved = solve_puzzle(n, givens, constraints)
        for r in range(n):
            out_lines.append(
                " ".join(map(str, solved[r * n:(r + 1) * n]))
            )
    return "\n".join(out_lines) + "\n"


def main():
    data = sys.stdin.buffer.read()
    if data.strip():
        sys.stdout.write(solve_batch(data))
        return
    # Fallback: no stdin payload, solve /input/*.in into /output/*.out.
    input_files = sorted(glob.glob("/input/*.in"))
    if not input_files:
        return
    os.makedirs("/output", exist_ok=True)
    for path in input_files:
        with open(path, "rb") as handle:
            result = solve_batch(handle.read())
        name = os.path.basename(path)
        out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
        with open(os.path.join("/output", out_name), "w") as handle:
            handle.write(result)


if __name__ == "__main__":
    main()
