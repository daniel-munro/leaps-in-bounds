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

## Thirteen centers and an integer search with a local proof

[Joós (2020)](https://doi.org/10.1007/s00010-020-00753-y) proved
the optimum. The following independent proof uses the coordinates of
the existing upper witness credited to Melissen (1993). It excludes
strict improvement and leaves the classification at equality aside.

Write L = 2 + 2√3/3 + √6/3. If a smaller triangle than the claimed
side 2L + 2√3 held the disks, normalize the three side distances in
the triangle of centers to sum to 16384. In an equilateral triangle
of side 16384 the ordinary squared distance between these positions
is half the sum of squares of their three coordinate differences.
With ρ = 16384/L, ordinary distances must exceed ρ, so the squared
distance between any two normalized triples must exceed 2ρ². The
calculation uses ρ² ≥ 17021467.

A closed sector of ordinary radius ρ about a vertex has diameter ρ
because its angle is 60 degrees. Remove the points in these three
sectors and keep ten of the remaining points. Each retained point
is strictly farther than ρ from all three vertices, so we can adjoin
the vertices themselves. Divide the triangle into sixteen congruent
triangles using the grid with spacing 4096 in the triple coordinates.
The ordinary diameter of a cell is 4096 < ρ, so it contains at most
one point. Assign each point to any
containing cell. The three corner cells are occupied, so 286 choices
of three empty cells remain. Permuting coordinates reduces these to 57.

### Excluding boxes

Each cell starts with three closed coordinate intervals, subject
to the fixed sum. The three corner points are fixed exactly. After
every cut we use the sum to tighten all six endpoints. For a pair of
boxes, let x ≥ y ≥ z be the three differences in some order. They
sum to zero. If x ≤ A and −z ≤ B, then

    (x² + y² + z²)/2 ≤ A² − AB + B².

At (x,−z) the two partial derivatives of the quadratic on the right
are x−y and y−z. Both are nonnegative, and the quadratic remainder
is nonnegative. Subtract opposite endpoints to obtain A and B, using
zero if a difference is negative. Check all six coordinate orders.
If all six bounds are at most 17021467 the pair is impossible.

For each current pair of boxes, try cutting off a portion of one box
by an integer coordinate bound and excluding it against the other
box. The search used binary searches for cut positions, preferring
large reductions in the sum of widths. When no cut worked it split
a widest interval and explored both halves. A backward pass removed
steps whose omission still allowed the rest of the proof to replay.

The proof table retains 19685 one-sided cuts and 66 two-sided splits.
Of 123 leaves, 117 end with two incompatible boxes. The other six all
have empty cells 10, 11 and 13, using the zero-based numbering in
`T13.cell`.

### The six remaining leaves

Write each position as ρ times its reference triple of sum L plus a
displacement. In these leaves the largest absolute displacement of
any coordinate, D, is at most 60. For each of the 18 contact pairs
let e be the reference difference and δ the difference of the two
displacements. The identities ‖e‖² = 2 and ‖ρe + δ‖² > 2ρ² force
2ρ e·δ + ‖δ‖² > 0. Each component of δ has magnitude at most 2D
and their sum is zero, so ‖δ‖² ≤ 8D².

Take an integer triple r within one of 10000e in each coordinate.
The rounding costs at most 6D in the dot product, so
r·δ > −(40000D/ρ + 6)D. As ρ ≥ 4100 and D ≤ 60, the coefficient
40000D/ρ + 6 is below 592. Hence

    0 < 600D + r·δ.

These 18 inequalities, the fixed vertices, the zero sums of the
displacements and six constraints at the sides imply that every
absolute coordinate displacement is strictly below D. This contradicts
the choice of D, even when D = 0. A numerical linear program helped
find the scale. Lean proves every linear implication with exact
coefficients.

The three proof files start with `CircleInTriangleThirteen`. The
`Base` file contains the normalization and box lemmas. The `Local`
file checks the reference coordinates, contacts and contraction.
The last file decodes each integer as i + 16j + 256k + 2048t. For
k from 0 to 5 the proof keeps one side of the cut at t in cell i,
using j to rule out the other side. The first three codes retain
lower bounds and the next three retain upper bounds. Code 6 splits
cell i along axis j at t and supplies both children in preorder.
Code 7 ends a branch by a pair conflict when t = 0 or the local
proof when t = 1. The kernel checks the resulting proof terms and
the coverage of all triples.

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

## Seventeen centers, including one movable center

[Melissen (1993), Figure 2 and Table 1](https://doi.org/10.2307/2324212)
exhibits a configuration attaining separation (3 − √3)/6 on a triangle
of side one and marks optimality as conjectural.
[Melissen and Schuur (1995), Figure 2](https://ris.utwente.nl/ws/portalfiles/portal/6509759/Melissen95packing.pdf#page=5)
give three arrangements. In (a) one of the points can move. A local
argument for this arrangement can ignore that point and use the other
sixteen.

For a strict improvement, scale the triangle of centers to side
S = 327680. Pairwise distances now exceed ρ = S/(3 + √3). Keep the
three distances to the sides multiplied by 2/√3 as coordinates.
Their sum is S and the usual squared distance is half the sum of
the squares of their differences. At most one center can lie within
distance ρ of a given vertex, by the angle of 60 degrees. Keep fourteen
centers outside all three closed sectors and adjoin the vertices.
Assign these points to distinct cells in the triangular subdivision
into fifths.

Bound each coordinate in each occupied cell by an integer interval.
To discard one side of a cut, show that all points on that side
are too close to all points in some other occupied cell, using its
current bounds. There are six possible orders of the three coordinate
differences. For differences x ≥ y ≥ z with zero sum and bounds
A ≥ x and B ≥ −z, the usual squared distance is at most A² − AB + B².
Expanding the increase from (x,−z) to (A,B) gives linear terms with
coefficients x − y and y − z and a nonnegative quadratic remainder.
Use all six tests and cut either way when both sides need separate
proofs.

An impossible partial set of occupied cells excludes all its supersets.
Delete unnecessary occupied labels, close the surviving sets under the
two coordinate swaps, then branch on which cell of an obstruction is
missing. Eight missing labels exhaust all omissions. The Lean table
records which pairs and coordinates to use. It recomputes cut positions
by bisection and checks each discarded side separately.

Three terminal boxes need a local proof. For each of the corresponding
reference arrangements, write D for the largest absolute coordinate
displacement on its fixed sites. The boxes give D ≤ 1700. A displacement
difference has three entries summing to zero, each of magnitude at most
2D, so the sum of their squares is at most 8D². For each unit contact
with reference difference e, round 10000e to an integer triple. Its dot
product with the displacement difference must exceed −1000D. Indeed
the quadratic and coefficient errors together cost at most
(40000D/ρ + 6)D. These linear inequalities and the boundary conditions
make every signed coordinate displacement strictly less than D.

The [argument and two sets of checkers](https://github.com/seshat1789/leaps-in-bounds/tree/a833d95de24ee7248c77687243b3b60288a469d8/research/circle-in-equilateral-17)
include a separate certificate using integer linear combinations, along
with negative controls. The Lean proof derives the linear implications
directly.

## Rounding triangle packings with algebraic coordinates

For a construction at separation one, take Cartesian coordinates
with the lower left corner of the center triangle at the origin.
Double all coordinates and add (√3, 1) to obtain the centers of
unit disks. The outer side is twice the original side plus 2√3.

At 42 decimal places, rounding the original centers to nearest
leaves 9, 13 and 16 overlapping pairs for the orientations used
for 16, 18 and 19 disks respectively. Increasing the side alone
cannot fix a pair.
Instead, first dilate all centers and the triangle about the origin
by 1 + 10⁻⁴⁰. Round each Cartesian coordinate to 42 places and the
side up to 36. Each center moves by less than 10⁻⁴² in Euclidean
distance, so the dilation leaves room for both rounding errors in
a pair. The exact test can use integers alone. For instance, check
the signs before squaring √3 x ≥ y + 2 and √3 (s − x) ≥ y + 2.

* The [sixteen-site construction](https://github.com/seshat1789/leaps-in-bounds/blob/46c0827775ef59a3375bc97eb40e72207f7b3d0e/research/circle-in-equilateral-16/PROOF.md)
  uses the same scalar closure equation for the two frames of
  Melissen and Schuur. Choose the free point strictly inside its
  allowed region before rounding.
* For [eighteen sites](https://github.com/seshat1789/leaps-in-bounds/blob/376e7837c6d284cc4c758b82665e41e345af4eb8/research/circle-in-equilateral-18/PROOF.md)
  the near-wall gap at site 1 in Graham and Lubachevsky's Fig. 2.2
  matters. Treating this as a contact changes the equations. Construct
  the points from the base by circle intersections, then bisect on
  the distance between sites 12 and 15.
* For [nineteen sites](https://github.com/seshat1789/leaps-in-bounds/blob/7a9bddc07f119ee006776b9e1d73a393a1dba8a2/research/circle-in-equilateral-19/PROOF.md)
  the distances from the middle of the base to the two intermediate
  base sites are equal. Their common value solves a cubic. The
  remaining coordinates use a single additional square root after
  dividing vertical coordinates by √3.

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
give the argument for the 94 remaining symmetry classes.

Work backwards from each weighted sum and record exactly which
inequalities it uses. If a branch does not use the assumption
introduced by its parent split, its contradiction already applies
before the split. Dropping redundant splits can also shrink the
set of cells that must be occupied.

## Twenty-seven centers and a first omitted cell

With six subdivisions there are 36 cells and nine omissions. The
comparison cycles leave too many choices to test separately. For
each occupied subset found to be impossible, keep a bit mask of its
cells. Any realizable assignment must omit a cell of every mask.

Use the stronger inequality 15T − 4a > 15 in the normalization above.
Indeed, 2(15T − 4a)² − 225(T² + a² + (T − a)²) equals
210a(T − 2a) + 2a². This is nonnegative, the squared separation
exceeds two, and 15T − 4a is positive.
For each branch, sum the strict comparisons with positive integer
weights. In a weighted sum, each cell can contribute at most the
largest of its three coefficients, since the local weights are
nonnegative and add up to one. This can refute the branch without
explicitly storing the extra inequalities for nonnegativity.

For coverage keep the known omissions and the cells still eligible
to be omitted. Pick a mask disjoint from the known omissions. Branch
on its first eligible omitted cell, excluding earlier candidates
in later branches. With one omission left, several masks avoiding
the known omissions can finish a branch if no eligible cell belongs to all
of them. This avoids an explicit list of all 94,143,280 choices.

The [reconstruction scripts and proof](https://github.com/seshat1789/leaps-in-bounds/blob/fd2ed6b871b750df7824e29a18039e5150d265b8/research/circle-in-equilateral-27/complete/README.md)
use separate batches of exclusions so the whole set of arithmetic
proofs need not be constructed in memory at once.
