# Ramsey multiplicity constants

## Where record constructions come from

- **c₃** is Goodman's 1/4. A 2-vertex graph with one edge, blown up (red between the parts, blue inside), attains it.
- **c₄**: Parczyk, Pokutta, Spiegel and Szabó (`parczyk-pokutta-spiegel-szabo-2022`) publish their 768-vertex graph as graph6 in the Zenodo record's `graphs.zip` (`c4.graph6.txt`); its blow-up gives 4551721/150994944 exactly, in about 7 s. McKay's 2024 value and the 2026 values on Tao's page 89a come from step graphons with thousands of parts and fractional densities between parts, not Cayley graphs, so they are out of reach of the checker (see `certificates/blocked.yml`).
- **c₅**: the same Zenodo archive has a 192-vertex graph for 2320651/1358954496, but Pinho's round-4 construction (`pinho-2026-k5-round4`) beats it and is a Cayley step graphon on Z₂⁸: 0/1 masks plus 16 elements of density 2648/4041. It checks in about 6 s.
- **c₆**: Deza, Franek and Liu (`deza-franek-liu-2012`) color Z₂¹⁰ by Hamming weight: red for weights {0, 1, 3, 4, 7, 8}. Franek's 2002 coloring uses {1, 3, 4, 7, 8, 10}. Each takes about 25 s. Later 2026 records (SK, SCiEL) are larger step graphons.
- **c₇**: Van Horn's coloring (`van-horn-2026`) is a 0/1 Cayley graph on Z₂¹⁰ from a bent function, with 496 red elements counting 0. It takes about 2.5 minutes, the slowest certificate here. Pinho's slightly better value uses fractional densities and is too slow.

## Checking

- Densities are counted over all maps of t vertices to the parts, not only injective ones, so a graph's own diagonal (each part monochromatic, blue) counts. The graph6 format means red edges between parts and blue inside them.
- For a 0/1 Cayley graph the checker counts cliques in the neighborhood of 0, which is fast. Fractional densities fall back to a slower weighted recursion over the group.
- The unit test used here compared both counts with brute force over all maps on small random cases.

## Lower bounds

For the lower bound on $c_3$, put $s_{xy}=1$ on red edges, $-1$ on blue edges and $0$ on the diagonal. On three distinct vertices, $1 + s_{xy}s_{xz} + s_{yx}s_{yz} + s_{zx}s_{zy}$ is four for a monochromatic triangle and zero otherwise. Summing over all ordered triples gives $n^3+3\sum_x(\sum_y s_{xy})^2$. Triples with exactly two equal entries contribute $6n(n-1)$ in total, and the constant triples contribute $n$.

Removing these terms and accounting for the six orders of a triangle gives Goodman's formula in the form $24M=n(n-1)(n-5)+3\sum_x(d_R(x)-d_B(x))^2$. Dropping the squares gives a monochromatic fraction of at least $1/4-3/(4(n-2))$ for $n\ge3$. The proof in `RamseyMultiplicityThree.lean` counts the six orders directly against the graph and complement clique sets.

For t ≥ 4, the lower bounds come from flag algebra computations (Sperfeld, Nieß, Vaughan's Flagmatic, Grzesik, Lee, Lidický and Volec, and 2026 entries on Tao's pages). Each needs a Lean proof; none was tried.

## Pitfalls

- Deza, Franek and Liu's text gives 0.74444·2⁻¹⁴ for c₆, but their coloring's exact value is 25578849643·2⁻⁴⁹ ≈ 0.744443·2⁻¹⁴, slightly larger; the recorded value is their Prop. 1's 0.7445·2⁻¹⁴.
- A referee value of 0.715527·2⁻²⁰ for c₇ from Franek's coloring is below its exact value 786730270789·2⁻⁶⁰, so it isn't recorded.
- Franek credits c₅ < 0.8801·2⁻⁹ to Jagger, Šťovíček and Thomason (1996), but it is in Thomason (1997, Section 6), as is c₆ < 0.7641·2⁻¹⁴. The 1996 paper's only value is 0.835·2^(1−C(t,2)), for every t ≥ 6 (remark after Theorem 12).
- Tao's pages list some 2026 entries that don't improve the record (Staroselets and Aslam for K₄, Pinho round 3 for K₅); these aren't recorded.
