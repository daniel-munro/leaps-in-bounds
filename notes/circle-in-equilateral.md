# Packing unit circles in an equilateral triangle

## Nine centers and a cycle of six cells

Let the triangle of centers have height 3r. For a strict improvement
on the triangular packing, r would be less than √3. The distances
x, y and z of each center from the three sides sum to 3r. If two
centers differ by at most r in each coordinate, their squared distance
is at most 4r²/3. To see this, the three coordinate differences sum to
zero. Two have the same weak sign, so the sum of their squares is at
most the square of the remaining difference. The squared Euclidean
distance is two thirds of the sum of all three squares.

Divide the sides into thirds and draw parallels to form nine cells.
Each is the intersection of the coordinate plane x + y + z = 3r with
a box of width r in all three coordinates. The lower corners of the
boxes are the permutations of (r,0,0), (r,r,0) and (2r,0,0). Assign each
center to one containing cell. Every cell must receive exactly one.

The first two groups of three form a cycle around the center. For
example, from (r,0,0) to (r,r,0), the second coordinate must increase
by strictly more than r, since the other two can change by at most r.
At each cell of the first group the two coordinates used on its
outgoing edges sum to at least r. At each cell of the second group
the two coordinates on its incoming edges sum to at most 3r. Thus
the six edges together require a total increase greater than 6r,
but permit at most 3 × (3r − r) = 6r.

## Fourteen centers and cycles with turns

Use the same side distances with sum 4r. The subdivision into fourths
has sixteen cells. The ten upright cells have lower corners r times
nonnegative integer triples summing to three. The six inverted cells
have lower corners r times triples summing to two. Any assignment
of the fourteen centers to containing cells must omit two labels.

Assign three nonnegative weights of sum r to each occupied cell. For
an upright cell, use the three distances above the coordinate lower
bounds. For an inverted cell, use the three distances below the upper
bounds. Across a shared edge, two of the coordinate intervals coincide.
Separation therefore requires a difference greater than r in the
remaining coordinate. The two weights for this coordinate sum to
more than r.

On a simple cycle, the two weights used at each vertex are distinct
and sum to at most r. Adding the strict edge inequalities is impossible.
This argument alone eliminates 96 of the 120 pairs of omitted labels.

For the other pairs a cycle can bypass an intermediate cell. For
example, consider the upright cells with labels (2,1,0) and (1,2,0).
Call their weights u and v. Separation implies either u₁ > v₁ or
v₂ > u₂. In either case u₂ + v₁ < r. These are precisely the weights
used on the ordinary edges to (2,0,0) and (0,2,0). Thus the endpoints
of this turn together contribute less than r. The inverted version
reverses the two comparisons and exchanges the weight indices.
The bypass does not require the intermediate cell to be empty.

Seven cycles suffice. Three use only ordinary edges, three have two
turns each, and one has three turns. In each cycle the ordinary
edges use weights totaling strictly more than r per edge. Group these
weights at the single vertices and at the paired endpoints of turns.
There are as many groups as ordinary edges and each contributes at
most r. The label table is in `T14/Coordinates.lean`, the exhaustive
check of omitted pairs in `T14/Occupancy.lean` and the seven sums in
`T14/Cycles.lean`.
