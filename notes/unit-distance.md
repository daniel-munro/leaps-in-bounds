# Erdős unit distance problem

## Lower bounds: Moser lattice search

Exact points in the Moser lattice, the integer combinations of 1, ω₁, ω₃ and ω₁ω₃ with ω₁ = e^{iπ/3} and ω₃ = (5 + i√11)/6, so coordinates lie in Q(√3, √11). The lattice has 18 unit vectors (Engel et al. 2024), so a point (a, b, c, d) is adjacent to (a, b, c, d) + u for those 18 u. Searches reached every n from 2 to 30:

- n ≤ 26 and 28: a beam search from a single point, adding one lattice point at a time (keeping 400 graphs per size, after canonizing under the lattice's 12 rotations and reflections and translation) with two rounds of backward passes that delete a point. It matches the records for n ≤ 28 except n = 27 (it reaches 80, like plain beam search in Engel et al.), 29 (88) and 30 (92).
- n = 27 to 30: the Minkowski sum of three unit triangles of the lattice, found by trying all triples of its 18 triangles at the origin, gives H(3, 3) with 81 edges; adding three more points exhaustively gives 85, 89 and 93.

Engel et al. searched the Moser lattice up to n = 100 with no improvement for n ≤ 30.

## Upper bounds

`UnitDistanceTuran` applies Turán's theorem to the four-clique exclusion
in `UnitDistanceFour`. The resulting bound ⌊n²/3⌋ is sharp for two, three
and four points. Already at five points it allows eight edges, so the
four-clique exclusion alone cannot give the sharp bound of seven.

Lean proofs reached n = 4 to 9: u(4) ≤ 5 and u(5) ≤ 7 (`UnitDistanceFour`, `UnitDistanceFive`), and u(6) ≤ 9, u(7) ≤ 12, u(8) ≤ 14 and u(9) ≤ 18 (`UnitDistanceSix` to `UnitDistanceNine`, by deletion counting, with u(8) excluding the forbidden graph F(6,9,1) by a midpoint argument).

For ten points, `UnitDistanceTen` uses the eight- and nine-point proofs
without enumerating graphs. Suppose there are at least 21 unit pairs.
Every degree is at least three. Deleting a degree-three vertex leaves
nine points of degree four each. The three neighborhoods of its former
neighbors cover all nine points, with each pair overlapping once. This
forces a path on a unit circle to which the F(6,9,1) exclusion applies.

Otherwise every degree is at least four. Some center has five or more
neighbors. Counting edges incident with this ring puts all its points
on one regular hexagon. The sixth power of the complex displacement
from the center is constant on any connected part of the ring. If two
different values occur, the short-circle bound applied to one class and
its complement gives at most r − 2 unit edges among r ring vertices.
Among points outside the ring and distinct
from the center, all but at most one touch two ring vertices. Those
double neighbors lie at radius √3 on a second regular hexagon, so no
two of them are a unit apart. This contradicts the minimum degree.

For eleven points, `UnitDistanceEleven` starts with the same ring
argument. With at least 24 edges, deletion forces minimum degree four.
The ring bounds restrict every larger degree to five. A degree-five
vertex sees three edges among its neighbors and has at most one
degree-five neighbor. If it has one, every point outside its closed
neighborhood has exactly two neighbors on its ring.

Choose four degree-five vertices. On the other seven vertices, let k
count neighbors among the four. The sum S of k is at least 16. If no
adjacent chosen pair shares two neighbors, counting ordered pairs
with a common neighbor gives ∑ k² ≤ 2S + 4. But k² ≥ 5k − 6 would
then give 3S ≤ 46. So there are adjacent vertices A, B among the
four with two common neighbors P, Q.

Each center has two private neighbors. Each private neighbor sees
exactly one point among P, Q and the opposite private pair. Since P and
Q have degree four, this leaves an even number of contacts from P, Q
to the three vertices outside both neighborhoods. Each of the three
can see at most one of P, Q, so one sees neither. It must see all four
private neighbors. An edge between the two private pairs would then
give three parallelograms whose vector identities identify two distinct
vertices. Without such an edge, all three outside vertices see the same
two private neighbors of A, also impossible.

For twelve points, `UnitDistanceTwelve` reuses the same hexagon lemma.
At least 28 edges would force minimum degree five by deletion. Around
any center with d neighbors, the degree sum on the ring is at most
d + 2d + 2(11 − d), so d = 5. The ring spans at most four edges and
the six exterior points can each touch it at most twice. Equality in
both bounds is necessary. The ring therefore lies on a regular hexagon
and the six exterior points form an independent set, contradicting
minimum degree five.

For thirteen points, `UnitDistanceThirteen` uses deletion twice. At
least 31 edges would force every degree to be at least four. No two degree-four
vertices could be adjacent. Neighborhood counting gives a degree-five
center whose five neighbors have degree sum at least 24. Three edges
lie on this ring. At least six of the other seven points touch the
ring twice. For such a point x with contacts a, b and center o, the
parallelogram identity gives x − o = (a − o) + (b − o).

The sixth powers of the complex ring displacements split the five points
into two classes. A sum from a single class would have radius √3.
Among exterior points with two ring contacts, it could touch at most
one other point, itself a sum from the other class. To reach degree
four these points would have to be adjacent and both have degree four.
Therefore each sum uses both
classes. Since the classes have five points in total, their product
has size at most six. Equality forces all six sums of a three-point
path and a two-point edge.

Each column of this grid is a translated path. Its middle point has
five known neighbors. A sixth would require a degree-four neighbor on
the ring, but both of its ring neighbors have degree five. The two
endpoints already share the middle point and the corresponding ring
point. The one remaining exterior point can therefore see at most one
point per column, plus one on the ring, a contradiction.

For n ≥ 10, Alexeev, Mixon and Parshall's bounds are computer-assisted (enumerating graphs free of 74 forbidden subgraphs, then a custom embedding solver), and Ágoston and Pálvölgyi's for 22 ≤ n ≤ 30 come from a crossing-number inequality (the proposition in their Section 6), which could be more tractable to formalize, though it rests on a multigraph crossing lemma.

## Ideas

One of Alexeev, Mixon and Parshall's densest 17-vertex graphs isn't in the Moser ring, so searches beyond the lattice (other lattices with many unit vectors, Ruhland arXiv:2410.16172, Radchenko 2021) could be worth trying for 22 ≤ n ≤ 30, where gaps remain (60-61 for n = 22 up to 93-110 for n = 30).
