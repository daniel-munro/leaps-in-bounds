# Packing unit circles in a square

## A maximum-width proof for nine centers

Schaer's subdivision places one point in each of the nine equal cells. Scale the points to `[0,6]²` with pairwise distances at least 3. In either coordinate, measure the width of a point with coordinate `t` by `t` in the first cell, `|2t−6|` in the middle cell and `6−t` in the last cell. The largest of the eighteen widths is at most 2.

If this maximum is positive, call it `s`. In a row the vertical difference is at most `s`. Each horizontal gap must exceed `3−s/2`, since `s²+(3−s/2)²<9` for `0<s≤2`. The two gaps then make all three horizontal widths in that row strictly smaller than `s`. The same reasoning in each column does this for the vertical widths. This contradicts attainment of the maximum, so the grid is the only configuration. This finite argument implements the shrinking boxes in [Schaer (1965)](https://doi.org/10.4153/CMB-1965-018-9).

## Seven centers using four quadrants

Scale the center square of a hypothetical smaller packing to side
2 + √3. Every pair of centers must now be strictly more than two units
apart. A quadrant has side less than 1.87, so for a pair in one
quadrant both coordinate gaps must exceed 0.70. Of the three pairs
among any three centers there, at least two would have horizontal gap
at most 1.87 − 0.70 = 1.17. Likewise at least two would have vertical
gap at most 1.17. One pair would therefore have squared distance at
most 2 × 1.17², below four. Thus a quadrant holds at most two centers.

Reflect to put the singleton in the bottom-left quadrant. Sorting each
other pair from left to right leaves eight vertical orders. Measure
coordinates in units of 1/10000. If the vertical gap is at most D ticks
and k² + D² ≤ 400000000, the horizontal gap must be strictly greater
than k ticks. The same implication holds with the axes exchanged.
This gives a short sequence of integer comparisons and interval splits
for each vertical order.

Only one case needs a local argument. Write L = 2 + √3. Six centers
then lie within 1/100 in each coordinate of (0,0), (2,0), (0,2),
(2,2), (L,1) and (1,L). Expanding the eight squared contact distances,
each quadratic remainder is at most 1/50 times the sum of absolute
coordinate displacements. The resulting linear inequalities are
inconsistent. This last step allows the seventh center to move freely.

The [optional generator](https://github.com/seshat1789/leaps-in-bounds/tree/a7470db29e42932c5d0b00a9294227d68b1a46de/research/circle-in-square-7)
reproduces the eight case files. Lean checks the interval inequalities
and every split without running the generator.
