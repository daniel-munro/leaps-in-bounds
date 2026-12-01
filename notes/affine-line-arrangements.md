# Arrangements of lines in the affine plane

## Verified lower bounds by explicit realizations

A lower bound of `N` is certified by `N` integer arrangements of pairwise different combinatorial types (see the family in [certificates/README.md](../certificates/README.md)). The known values for up to 7 lines are all realizable: an arrangement of `n` affine lines is an arrangement of `n + 1` projective lines with one marked as the line at infinity, and every arrangement of at most 8 pseudolines is stretchable (Goodman and Pollack). So matching the literature is a matter of finding a realization of every type.

- 1 to 6 lines: matched (1, 2, 4, 9, 47, 791), with coefficients of at most 16.
- 7 lines: matched (37830), by a generator: see [below](#all-37830-types-of-7-lines-by-extension-in-the-dual-plane-november-2026). Before that, the grid search found 34594 of the 37830 types in about 5 rounds of 96000 random arrangements each, and was still finding a few hundred new types per round when stopped.

How the realizations were found (Python, exact rational arithmetic, using `arrangement_type` from `scripts/certificates/families/line_arrangement.py` to tell types apart):

1. Random subsets of the lines through two points of a `k x k` grid, `k` from 3 to 6. Small grids have lots of concurrencies and parallels, so this finds almost every degenerate type with tiny coefficients: 790 of the 791 types of 6 lines in under a minute on 8 cores. The one it missed was 6 parallel lines.
2. Extending arrangements of `n - 1` lines by one line: through two vertices, through a vertex parallel to a line or in a direction between two critical directions there, parallel to a line between two vertex offsets, or through two random points near vertices.

Rounding to small integers works for arrangements in general position, but not for degenerate ones, since rounding breaks the concurrencies. Extending by lines through vertices makes coefficients grow quickly (to 20 digits for 6 lines), so the grid search is the better source of degenerate types.

## Initial bounds for 7 to 12 lines

Certified with random arrangements, without trying to reach every type, sized so that the checker takes about 1.5 to 2 minutes of CPU (it measured about 8 ms per arrangement of 7 lines and 12 ms of 8 on a busy machine, rising to roughly 50 ms for 12): 12000 for 7 lines, 8000 for 8, 5500 for 9, 4000 for 10, 2700 for 11 and 2000 for 12. Each arrangement is, with probability 0.7, lines through random pairs of points of a `k x k` grid (`k` from 3 to 6), and otherwise random lines in general position with small coefficients; types were deduplicated by a hash of `arrangement_type`. For 7 lines, 28760 draws gave the 12000 types; for 8 lines and more almost every draw is a new type, so the counts are limited only by the checker's time. Files are 80 to 100 kB with xz, so a faster checker (the canonical form tries `4n` relabelings with exact fractions) would allow much more.

## Generator witnesses (November 2026)

With the faster checker for arrangements in general position, the bounds for 8 to 12 lines are now certified by [generators](../certificates/README.md#generators), with bounds that increase with the number of lines: 160000 for 8 lines, 600000 for 9, 702000 for 10, 752000 for 11 and 802000 for 12. Running the generator and checking its output took 31 minutes for 12 lines and 14 to 24 minutes for the others, with 4 running at once on an 8-core laptop.

Each generator draws two kinds of arrangement, and prints one when its canonical form is new. In general position: random lines `a x + b y = c`, redrawing any line parallel to an earlier one, with `|a|, |b| <= r` and `|c| <= 2 r`, where `r` is from 3 to 9 for 8 lines (small coefficients reach more of the rarer types) and from `n - 3` to `n` for more. Redrawing parallel lines matters: drawing whole arrangements and rejecting those not in general position made the generator for 12 lines about 25 times slower. Not in general position: random lines through two points of a `k x k` grid, `k` from 3 to 6, as in the earlier search. The form is `general_arrangement_type` in general position, and otherwise the same walk around the ends, listing along each line its vertices, each as the set of other lines through it. Arrangements of the same type get the same form. In general position it agreed with `general_arrangement_type` on 374 random arrangements of 5 to 12 lines. On 4500 random grid arrangements of 4 to 6 lines, it gave the same form to each one's image under a random affine map (some reversing orientation, with rescaled coefficients and renumbered lines), and as many forms as `arrangement_type` gave types (527), so it didn't merge any types there.

Arrangements not in general position cost far more to check, since `arrangement_type` computes all the covectors with exact fractions: alone, about 4 ms for 8 lines, 8 ms for 10 and 15 ms for 12, against 0.2 to 0.55 ms in general position, and several times more with other jobs running. So the witnesses for 9 to 12 lines are in general position except for 2000 arrangements each, and are a little larger than those for [arrangements in general position](affine-line-arrangements-general-position.md#generator-witnesses-november-2026) with the same number of lines. For 8 lines, there are only 38609 types in general position, and random draws find new ones slowly after about 30000 (32000 took about a minute), so the witness has 34000 of them and 126000 others. A first try with 300000 for 8 lines and about 1.2 million for 12 passed, but took 46 and 63 minutes with 8 jobs at once, and the checker used 4 GB for 8 lines, so the counts were cut back.

The limits now are the checker's time, and its memory, about 1.5 GB per million arrangements in general position and roughly 15 GB per million others. A faster key for arrangements not in general position, like the crossing-order key, would allow much larger bounds for the affine family, since nearly all types of 8 or more lines are not in general position. The 200 MB limit on a generator's output would allow about 2 million arrangements of 12 lines.

## All 37830 types of 7 lines, by extension in the dual plane (November 2026)

`affine-line-arrangements-7-lower-37830` matches the known value with a [generator](../certificates/README.md#generators), by the same method as for [8 lines in general position](affine-line-arrangements-general-position.md#all-38609-types-of-8-lines-by-extension-in-the-dual-plane-november-2026), but using every face of the dual arrangement rather than only its cells:

1. Start from the 791 arrangements of 6 lines in the existing witness (embedded, 6.5 kB).
2. A new line `y = m x + k` is a point `(m, k)` of the dual plane; the lines through a vertex `(x0, y0)` of the arrangement are the dual line `k = y0 - m x0`, and the lines parallel to a line of slope `s` are the dual line `m = s`. The type of the new arrangement is constant on each face of this dual arrangement, so take every vertex of it (lines through two vertices, or through a vertex parallel to a line), a point inside each edge (through one vertex, or parallel to a line), points on both sides of each of those (cells), except the points that are the lines themselves, which split the dual lines `m = s` too. About 500 points per arrangement; 37821 types, in about 10 minutes of CPU with exact fractions.
3. Mark a different line as the line at infinity, by a projective map, in each arrangement found, repeating on the new ones: an arrangement of 7 lines is one of 8 projective lines with one marked, lines parallel when they meet on it. This found the last 9.

No rounding is possible for degenerate arrangements, but starting from the small coefficients of the 6-line witness keeps them to at most 9 digits. The generator took about 14 minutes of CPU on a busy 8-core laptop, and checking its output about 4 more. Types are told apart with the generator's form (the lines through each vertex, along each line, from the ends in order around a large circle); on the 37821 arrangements from step 2 it gave exactly as many types as the checker's `arrangement_type`, which took about 10 minutes for them. Deleting a random line and adding one back in every face, instead of step 3, found 4 of the 9 in about 4 minutes.

## 9 lines from the search in general position (November 2026)

`affine-line-arrangements-9-lower-3110345` is the generator for [9 lines in general position](affine-line-arrangements-general-position.md#9-lines-3110345-types-november-2026), whose 3110345 types count here too, and are cheap to check. For 8 lines the same idea would give the 38609 types in general position plus the 126000 others of the 160000 witness, a small gain not made here. Larger bounds for 8 lines need types not in general position, which the checker handles about 100 times more slowly; extending the 37830 types of 7 lines through every face of the dual arrangement would give millions of them, but too many to check in an hour with `arrangement_type`.

## Eight lines from the projective classification

The published realizability classification gives **4,132,609 combinatorial types of eight distinct real affine lines** after counting choices of the line at infinity up to symmetry. Of these, **4,132,604 admit integer equations**. The second count gives a ceiling for exhaustive searches with the integer `lines` witness format.

Adjoin the line at infinity to an affine arrangement. The result is a projective type on nine lines with one marked element. Two marks on a projective type yield equivalent affine arrangements precisely when a permutation preserving its chirotope up to reorientation carries one mark to the other. The number of affine types contributed by each projective type is therefore the number of orbits of its nine labels under these permutations. A chosen real line can be sent to infinity by a real projectivity. The rank-two case gives one additional type, the all-parallel arrangement. Rank three already includes eight lines concurrent at a finite point. This is the covector equivalence used in the project's statement. A rigid-isotopy enumeration would additionally require information about realization spaces. [Finschi and Fukuda, §§2.2, 3.3, 3.5 and Table 3](https://www.cs.mcgill.ca/~fukuda/download/paper/cgspc020924.pdf)

Finschi and Fukuda count 4,134,939 abstract rank-three affine types. Fukuda, Miyata and Moriyama classify 460,779 of the 461,053 underlying projective types as realizable. In their 274 nonrealizable types, three have two marking orbits, nine have three, twenty have six, and 242 have nine. These remove 2,331 affine markings. This gives 4,134,939 − 2,331 + 1 = **4,132,609**. As an independent check, two implementations summed the markings over all 460,779 realizable parents and agreed for every parent. Their sum was 4,132,608, including the 38,609 general-position types. [Fukuda, Miyata and Moriyama, Theorem 1.1](https://arxiv.org/abs/1204.0645)

The same authors identify Perles' configuration as the only realizable projective type here requiring irrational coordinates. Its incidence pattern singles out row 456116 (one-based) of the real rank-three file. Its five marking orbits are {0,1}, {2,3}, {4}, {5,6} and {7,8} in the file's zero-based labels. Every rational projective realization can send any of its lines to infinity by a rational transformation. Conversely, adjoining the line at infinity to rational affine equations gives a rational projective realization. Clearing denominators then gives the integer-equation count. [Fukuda, Miyata and Moriyama, Theorem 4.1](https://arxiv.org/abs/1204.0645) · [Pak and Wilson, p. 6, for the incidences](https://www.math.ucla.edu/~pak/papers/Fary-full31.pdf)

The [standard-library replay script](../scripts/research/count_affine_eight.py) verifies the archive hashes. It reads the 274 nonrealizable classes in their available rank-six dual representation, which has the same element-permutation group. It enumerates relabelings preserving vanishing minors and solves the sign equations over the field of two elements. Supplying the second file also checks the Perles identification against every realizable class. Both inputs are the classification authors' original files. [Archived nonrealizable duals](https://web.archive.org/web/20110722081730id_/http://www-imai.is.s.u-tokyo.ac.jp/~hmiyata/oriented_matroids/n_n9r6.zip) · [Archived realizable rank-three catalog](https://web.archive.org/web/20110722081745id_/http://www-imai.is.s.u-tokyo.ac.jp/~hmiyata/oriented_matroids/r_n9r3.zip)

```sh
python scripts/research/count_affine_eight.py n_n9r6.zip r_n9r3.zip
```

OpenAI Codex prepared and cross-checked this calculation. Its input is the published projective classification. The project's verified integer-witness bound remains a separate record.

### Emitting every rational eight-line chart

The standard-library script `scripts/research/emit_rational_eight_line_charts.py` reads a local copy of Fukuda, Miyata and Moriyama's matrix representation archive, `realization93_mat.zip`. Its SHA-256 is `da69eaf8a6d583e0d2872591864fdc7cd755e76f9866061d2a3b5094fc4a4289`. The archive contains 460,779 labeled projective realization matrices. Catalog number 456390, row 456116 of the realizable-class list, is the unique irrational Perles type. [Classification paper, Theorem 4.1](https://arxiv.org/abs/1204.0645) Â· [Archived matrix representations](https://web.archive.org/web/20110722082205id_/http://www-imai.is.s.u-tokyo.ac.jp/~hmiyata/oriented_matroids/realization93_mat.zip).

With Python 3.11 or later, run either command.

```sh
python scripts/research/emit_rational_eight_line_charts.py realization93_mat.zip --digest-only
python scripts/research/emit_rational_eight_line_charts.py realization93_mat.zip --output rational-eight-lines.txt
```

The script clears each column's denominators by a positive factor, divides by its integer gcd, and checks all 84 signed determinants against the published chirotope. Each of the 460,778 rational matrices supplies nine choices of the line at infinity. Substituting its homogeneous equation as the new coordinate Z, then setting Z=1, gives eight affine equations. Each equation aX+bY=c is normalized to primitive integer coefficients, with its first nonzero normal coordinate positive. The final row consists of eight parallel lines. The output contains 4,147,003 rows, including equivalent markings, with 374,662,071 LF-terminated ASCII bytes and SHA-256 `b37af3b619e1f5af6fe7f9f04af17759d5c73270033b26ba281774d342c3f141`.

The classified marking orbits and the five Perles orbits give 4,132,604 rationally realizable types. Independently, the [accelerated family checker proposed in PR 172](https://github.com/daniel-munro/leaps-in-bounds/pull/172) evaluated all 4,147,003 emitted rows and found exactly **4,132,604 distinct canonical digests**. This full pass took 820 seconds with six workers. The SHA-256 of the eight-byte digests in source order was `45d12d6d2f697462c5004ea84c87076849e93e6c94e73a0a68f623c3c7cdb808`. The unmodified upstream checker separately evaluated 460 sampled rows, and its orbit count matched for all 51 sampled projective matrices. Another geometric check reconstructed the source signs from 153 charts. All 460,779 matrix headers matched the separately published sign catalog.

The generated text file can also be streamed through the selected checkout's family canonicalizer from the repository root in its normal Python environment:

```sh
PYTHONPATH=scripts python -c 'import sys; from certificates.streaming import count_distinct, map_batches; from certificates.families.line_arrangement import type_digests; print(count_distinct(map_batches(type_digests, sys.stdin, 256, 8, False)))' < rational-eight-lines.txt
```

The expected result is `(4147003, 4132604)`. The reader supplies the authors' matrix archive. OpenAI Codex with GPT-6.2 Astra researchers wrote and checked the emitter.

## Bounds for nine to twelve real lines

These are bounds on combinatorial types of distinct real affine lines, including parallels and multiple intersections. Reflections are identified. The nine-line lower bound uses the individual realizations and chirotopes of Fukuda, Miyata and Moriyama (FMM). The upper bound uses Finschi’s ten-element catalog. [FMM classification](https://arxiv.org/abs/1204.0645) · [Finschi catalog, rank three on ten elements](https://finschi.com/math/om/?p=catom&rank=3&card=10)

| Affine lines | Lower bound | Upper bound |
|---:|---:|---:|
| 9 | 465,102,958 | 950,301,931 |
| 10 | 49,583,779,910 | 1,122,575,390,115,353,816 |
| 11 | 5,016,922,446,176 | 76,516,031,474,489,603,802,000 |
| 12 | 485,902,308,990,568 | 5,214,102,492,338,210,846,195,161,056 |

### Placing the line at infinity

In the dual projective plane the line at infinity is a marked point. Deleting it from a nine-line affine type leaves nine projective points. Fix one labeled, connected, rank-three parent type and a realization. Draw all its distinct joining lines. A new point in any open face, open edge, or vertex other than an original point gives a labeled extension. These strata give distinct extensions. On the sphere double cover, the signs of the triples consisting of two old points and the new point distinguish the strata up to a common reversal. A change of column signs fixing the old chirotope up to overall sign is constant on every matroid component, as can be seen by exchanging one element of a basis. For a connected parent this leaves only the common reversal. If its automorphism group on labels has order $g$, then $s$ distinct labeled extensions give at least $\lceil s/g\rceil$ types with the new label marked. This holds even if some symmetries of the type move its chosen geometric realization. Distinct parents are distinguished by deleting the mark.

Write $E$ for the number of edges of the arrangement of joins. Projective Euler gives $V+E+F-9=2E-8$ available strata. We counted them with integer cross products on the authors’ rational homogeneous matrices, matching each matrix to its sign-record and checking all 84 determinants. For the single irrational parent, Perles’ configuration, exact arithmetic in $\mathbb Q(\sqrt5)$ gives 15 joins, 33 nonoriginal vertices and 206 available positions. Its group has order two. [Authors’ matrix archive](https://web.archive.org/web/20110722082205id_/http://www-imai.is.s.u-tokyo.ac.jp/~hmiyata/oriented_matroids/realization93_mat.zip) · [Positive sign catalog](https://web.archive.org/web/20110722081745id_/http://www-imai.is.s.u-tokyo.ac.jp/~hmiyata/oriented_matroids/r_n9r3.zip)

Multiple intersections among the joins can sometimes be separated. Hold every line through at least three old points fixed and hold every old point on at least two such lines fixed. Move the other points slightly on their sole such line or freely if they have none. This preserves all old incidences and determinant signs. The fixed joins consist of the lines through three or more old points and the ordinary joins of two fixed endpoints. At a multiple crossing away from the original points, distinct joins have disjoint sets of old labels. If one participating join is movable, moving its free endpoint breaks the concurrence with two other joins. Its endpoint can move transversely because an ordinary join differs from the constraint line of that endpoint. There are finitely many conditions. A sufficiently small generic choice for the movable points breaks every such extra concurrence without creating any new one.

Let $d_i$ be the number of distinct joins through original point $i$, and $D$ the number of pairs of joins with disjoint label supports. In this perturbation the number of edges is

$$E=\sum_i d_i+2D-\sum_{v} a_v(a_v-2),$$

where $v$ runs over nonoriginal vertices with at least three fixed joins and $a_v$ counts those fixed joins. A crossing of $a_v$ fixed joins contributes $a_v$ edges to the incidence sum, whereas treating its pairs separately would contribute $2\binom{a_v}{2}$. The unperturbed realization also contributes one additional extension for each external multiple vertex whose joins no longer concur. Its new-point triple signs vanish on all those joins together, a zero pattern absent from the perturbed arrangement. These additional extensions may be included in the nine-line count; the larger-size calculation below uses only positions from a common realization.

For the 4,381 uniform parents, count the nonface positions in generic coordinates and the additional vanished vertices in the archived coordinates. There are 72 incidences at old points and 378 ordinary intersections of disjoint joins, giving 1,206 nonface positions per parent after the nine old points are excluded. Add Christ’s known 3,111,341 uniform marked children separately. The one disconnected rank-three parent has eight collinear points and one point off their line. Placing the mark on the eight-point line, on an ordinary join, or away from all joins gives three distinguishable children. A rank-two deletion with a marked coloop gives the central affine arrangement, and the rank-two completion gives the all-parallel arrangement. These contribute five further types. [Christ’s catalog](https://geometry.inf.ethz.ch/christt/linearr/)

### Excluding nonrealizable nine-line types

Each of the 274 nonrealizable nine-element parents produces nonrealizable marked children. Use a generalized point configuration, with a pseudoline through each rank-two flat. Keep its incidences at the marked old points and resolve extra crossings locally into simple ones. This preserves the old signs. A new point can be put on any stratum of the joins away from the original points. Keep every old join already containing it and use Levi enlargement for the missing joins. A new join through an old point cannot also pass through a second old point unless their existing join already contained the new point, since two pseudolines meet just once. The same sign-vector distinction applies. Here the number of edges is exactly $\sum d_i+2D$ because all nonoriginal crossings are ordinary. [Generalized point representation, Definition 2.2 and Theorem 2.3](https://arxiv.org/abs/1809.04236) · [Levi enlargement](https://arxiv.org/abs/1910.05388)

The 274 group orders are 1, 2, 3 and 6, with frequencies 242, 20, 9 and 3. Summing the ceiling of the number of positions divided by the group order gives 211,311 marked nonrealizable types. The sole uniform parent of order three has 442 face positions. Counting only its nonface positions leaves at least 211,163 **nonuniform** nonrealizable marked types overall. Finschi counts 95,052,532 projective types on ten elements, including 312,356 uniform ones. Each nonuniform type has at most ten possible markings, and the realizable near-pencil has only two. Add the exact realizable uniform marked total and the rank-two type. The upper endpoint is

$$1+10(95,052,532-312,356)+3,111,341-211,163-8=950,301,931.$$

### Placing several points

For each connected nine-point parent use a single perturbed realization with $s$ available strata, including $v$ vertices other than the original points. In each positive-dimensional stratum there is room for any finite number of distinct new points. A vertex can be used once. Placing $r=n-8$ ordered new labels therefore gives at least

$$N_r=\sum_{j=0}^r\binom rj(v)_j(s-v)^{r-j}$$

distinguishable tuples, where $(v)_j=v(v-1)\cdots(v-j+1)$. Their restrictions to the old labels and each new label separately distinguish different tuples. For a uniform parent discard the $442^r$ tuples using only open faces. Every surviving tuple gives a nonuniform arrangement. For a nonuniform parent keep all tuples. Divide by the parent's automorphism order and round up per parent. Now forget the first $r-1$ new labels, keeping the last as the line at infinity. A child has at most $(n)_{r-1}$ such ordered choices among its $n$ unmarked lines. Divide the sum by this number and round up. The all-parallel arrangement lies outside these families because its completion has rank two. Add this one type and the independently established general-position count or lower bound for each $n$. This gives the lower endpoints for ten, eleven and twelve lines. [General-position calculation](https://github.com/seshat1789/leaps-in-bounds/blob/3ed4f40803448e50dd232292235b866195d5e7da/notes/affine-line-arrangements-general-position.md)

### Encoding multiple intersections by triangles

For $m=n+1$ projective lines choose an auxiliary affine chart whose horizon misses all crossing points and axes in which all slopes are finite. All slopes $a_i$ are then distinct. Replace the intercept $b_i$ by $b_i+\epsilon a_i^2$ for a sufficiently small positive $\epsilon$. The uniform refinement keeps every nonzero triple sign. At an old multiple point with abscissa $x_0$, the new pairwise crossings have abscissae $x_0-\epsilon(a_i+a_j)$. Every three consecutive lines of that pencil in slope order bound a small triangular face. The segments contain no other crossing from that pencil, and all other lines miss a small disk around the original vertex. Mark these $k-2$ triangles for each $k$-fold vertex. Two consecutive marked triangles share two line labels, whereas different old vertices share at most one. Repeatedly merge marked triples sharing two labels to recover exactly the old pencils. Restore their zero triple signs in the uniform chirotope. The retained infinity label recovers the original affine type, including the all-parallel case when the whole projective arrangement was one pencil.

Let $t_k$ denote the number of old $k$-fold vertices. The number of selected triangles $h=\sum_{k\ge3}(k-2)t_k$ satisfies $3h\le\binom m2-t_2$. Kelly and Moser give $t_2\ge\lceil3m/7\rceil$ outside a whole pencil. A whole pencil has only $m-2$ selected triangles. Thus at $m=11,12,13$ at most 16, 20 and 24 triangles need marking. Blanc’s projective maxima bound the available triangles by 32, 40 and 47. Multiply the corresponding upper bound for **real general-position** affine types by $\sum_{j=0}^{h}\binom{T}{j}$, where $T$ is the triangle maximum. This gives the three upper endpoints in the table. [Kelly–Moser, Theorem 3.6](https://doi.org/10.4153/CJM-1958-024-6) · [Blanc, Theorems 2–3 and Remark 5.4](https://algebra.dmi.unibas.ch/blanc/articles/bestbound.pdf) · [General-position calculation and sources](https://github.com/seshat1789/leaps-in-bounds/blob/3ed4f40803448e50dd232292235b866195d5e7da/notes/affine-line-arrangements-general-position.md)

The [reproduction instructions](../scripts/research/affine_line_bounds/README.md) identify all three input archives and their checksums. The programs compute the groups and placement counts from those inputs. OpenAI Codex with GPT-6.2 Astra researchers prepared the proofs and compared the per-parent counts across independent implementations.
