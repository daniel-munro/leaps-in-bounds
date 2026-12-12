# Packing unit circles in an equilateral triangle

## Seven centers and two displacement bounds

Let r = √3. Following Melissen (1993), §2.2, use three regions near
vertices and three near sides. Work in the triangle of centers and
put any point less than two units from a vertex into its corner region.
Two such points are less than two apart because the corner angle is
60 degrees. Assign each remaining point to a nearest side, breaking ties
arbitrarily.

For side distances u, v, w with u smallest, the horizontal coordinate
along this side, scaled by r, is 2v + u. Outside the adjacent corner
region its square is at least 12 − 3u². For u between zero and one,
the chord 2r − (2r − 3)u gives a lower bound for this scaled coordinate.
For u at least one, use 2v + u ≥ 3u. Apply these bounds from both ends
of the side. If the triangle of centers has height less than 3 + r,
two points assigned to this side with vertical displacement t = |Δu|
have scaled horizontal displacement strictly below both 2r − (2r − 3)t
and 6 − 3t. In particular t < 2. Squaring the first bound for t ≤ 1
and the second for 1 ≤ t < 2 gives distance less than two.

## Eight centers and an extra midpoint cut

For eight and twelve centers, assume a strictly smaller triangle and
rescale the triangle of centers so that distances must be strictly
greater than one. Distances below are half those in the Lean proofs.
The separation threshold is one here and two in Lean.
The diameter of a convex polygon is at most one if every
pair of its vertices is at most one apart. Thus one can use closed
pieces and assign boundary points to any piece containing them.

For eight centers, use the partition of Melissen (1993), §2.3.
Take a triangle of side L = 1 + √33/3, with one corner A at the
origin and one side along the positive horizontal axis. Let O denote
the centroid, D = (L/2, 0), E = (1, 0), N = (√33/6, √3/6), and let
F be the reflection of N in the angle bisector at A.

The six triangles congruent to ADO give three corner pieces, three
side strips and three intervening gaps. In ADO, join N to all three
vertices. Split AD at E and AO at the midpoint of NF, joining both
marks to N. The strip consists of EDON and its reflection across DO.
The adjacent gap is NFO. The remaining piece at A has vertices A, E,
N, F and the reflection of E across AO. Eight points leave one of the
nine labels unoccupied. Some strip and both adjacent gaps must have
points. But each half of this strip together with the gap next to it
has diameter at most one, so only two points are possible.

## Twelve centers and two occupied middle triangles

Melissen (1993), §2.5 proves the sharp bound using a twelve-region
partition. The following symmetric cover uses thirteen regions.
It uses points from [Graham (1967), Figures 11–14](https://mathweb.ucsd.edu/~ronspubs/67_01_triangle.pdf#page=7).

Keep A, D, E, O as above with L = 2 + r and r = √3. Along AD put
M = (r, 0). On AO put B = (r/2, 1/2) and X = (3/2, r/2). On DO put
J = (L/2, 1/2). Cut the sector ADO along EB, MJ and XJ. The piece
AEB and its reflection in AO form one cap. BEMJX is one wing. MDJ and
its reflection across DO form one middle triangle. All six copies of
XJO get a single central label. Each of the three caps, six wings,
three middle triangles and central region has diameter at most one.

If twelve points occupy twelve distinct labels, some corner has points
in both its wings and both adjacent middle triangles. Indeed, the one
missing label can affect at most two corners. A point in a middle
triangle rules out the entire quadrilateral EMJX in the neighboring
wing, by the vertex distance test. This confines the two wing points
to BEX and its reflection across AO. Their union has diameter one,
a contradiction.

## Eleven centers and a cyclic ordering

[Melissen (1994), Figures 2 and 3](https://real-j.mtak.hu/7463/1/MTA_ActaMathHung_65.pdf#page=408)
suggest the following cuts. This proof leaves the seven outer points in place. It only rules out
strict improvement and makes no claim about the equality cases.

Let m = 1 + √6/3. If a triangle of side less than
4m + 2√3 = 4 + 2√3 + 4√6/3 held the disks, rescaling the triangle of
centers to side 2m would give eleven points at distances strictly
greater than one. As in the eight-center proof,
the Lean coordinates use twice this scale. Take A = (0,0), B = (2m,0)
and the third vertex above the horizontal side AB. Use the points

* E = (1,0), F = (2m − 2,0), D = (m,0), R = (2,0)
* G = (m/2, (√2 − 1/√3)/2)
* K = (3/2, √3/2), Q = (m, 1/√3).

Let U and V be the reflections of E and G in the angle bisector at
A. In cyclic order near A and along AB, draw the seven segments UK, VK, GK, EK, FQ, DQ and RQ. Repeat by rotations of 120
and 240 degrees about the centroid. These 21 segments are the spokes.

The three corner caps, each congruent to AEGVU, and the central hexagon
with vertices K, Q and their rotated images each have diameter at most
one. The other pieces are the convex hulls of consecutive spokes. To
check coverage, let O be the centroid and N the midpoint of VG. One
sixth of the triangle, ADO, is covered by AEG, ANG, KNG, EKG, EKF,
FKQ, FDQ and OKQ. The proof switches the diagonal DK to FQ in the
quadrilateral FDQK.

Number the spokes cyclically from 0 to 20. A point between spokes i
and i+1 can be written as (1−t)a + tb, with a on spoke i, b on spoke
i+1, and 0 ≤ t ≤ 1. Call t its phase. Pick any representation when
there is a choice. Direct substitution shows that all pairs of endpoints
on spokes at most three steps apart are at distance at most one.
Convexity extends this to all pairs of points on those spokes.

Two points in slots at most two steps apart are therefore at distance
at most one. For slots i and i+3, write the second point as (1−u)c + ud.
If t ≥ u, the first point minus the second is

    (1−t)(a−c) + (t−u)(b−c) + u(b−d).

This is a convex combination of three vectors of length at most one.
Strict separation thus forces t < u.

At least seven points must occupy the slots. They must be exactly three
steps apart around the cycle of 21 slots. Their phases would increase
strictly all the way around the cycle, a contradiction.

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

## Twenty centers and weighted comparisons

The same subdivision into fifths leaves five of the 25 cells empty.
Normalize the weights to sum to one. An upright and an inverted
cell can also meet at a single vertex. If their labels differ by
(1,1,−1), the three differences of the normalized coordinates are
u₁ + v₁, u₂ + v₂ and u₃ + v₃ − 2. Hence u₃ + v₃ < 1 is necessary
for separation. Together with the turns above, this gives comparison
cycles for 52,599 of the 53,130 choices of empty cells.

For the other choices, a stronger separation test helps. Write the
coordinate differences in some order and orientation as T, −a, a − T
with 0 ≤ a ≤ T/2. Then 4T − a > 4 is necessary. Otherwise (T,a) lies
in the triangle with vertices (0,0), (1,0) and (8/7,4/7). At each
vertex the squared norm is at most two, and convexity extends this
bound to the triangle. Branch on the possible coordinates and
orientations. A positive integer combination of strict inequalities
at each leaf contradicts the unit sums of the weights.

[Payan (1997)](https://doi.org/10.1016/S0012-365X(96)00201-4)
announced the extension to twenty centers. A separate
[certificate and Python checker](https://github.com/seshat1789/leaps-in-bounds/tree/f307ba00694493e4867fd2edbd4839ad23ada57d/research/circle-in-equilateral-20)
give the argument for the 94 remaining symmetry classes. This
case lies outside the current catalogue range and has no Lean
certificate here.
