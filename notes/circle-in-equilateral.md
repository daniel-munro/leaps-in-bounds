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
