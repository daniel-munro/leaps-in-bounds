# No-three-in-line problem

- Recent 2n-point solutions all have a symmetry: rot4 (quarter-turn) for even n, and rct4 (quarter-turn except on one long diagonal) for odd n. They came from constraint satisfaction (`prellberg-2025`), GPU enumeration, and a SAT solver (`heule-2026-06-17` and later).
- Extending by hand fails: placing a solution for n - 1 (148 points for n = 74, 152 for n = 76) in a corner of the larger grid, in all four ways, leaves no empty grid point that can be added without making three in a line. This gives only 2(n - 1) points for n = 75 and 77.

The only upper bound is the trivial 2n, since each row holds at most two points. Proving D(n) < 2n for a specific n would take an exhaustive search over all configurations, which has so far only been done within single symmetry classes.
