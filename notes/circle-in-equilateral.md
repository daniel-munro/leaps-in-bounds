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
