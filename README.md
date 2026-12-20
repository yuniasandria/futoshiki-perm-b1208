# Futoshiki Blitz Solver

`main.py` (pure Python standard library) reads a batch of Futoshiki puzzles
from stdin and prints each unique solution, one row per line, values
separated by spaces, with no blank lines between puzzles.

Input: `T`, then per puzzle `N K`, `N` rows of givens (`0` = empty), and
`K` inequality lines `r1 c1 r2 c2` meaning `grid[r1][c1] < grid[r2][c2]`.
If stdin is empty, it instead solves every `/input/*.in` file into the
matching `/output/*.out` file.

Method: inequality-chain cell bounds, cached row permutations filtered by
givens/bounds/horizontal inequalities, fewest-candidates-first row DFS with
column bitmasks and vertical inequality checks, and an MRV bitmask cell
solver as fallback for loose large grids.
