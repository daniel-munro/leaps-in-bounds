# Equiangular lines

## Certificates here

Lower bounds for d = 5 to 42 are certified by Seidel-matrix witnesses (graph6 plus `lambda`), built on 2026-11-29 from published constructions and checked with the family's checker:

- d = 5, 6, 7 to 14: Petersen graph, Clebsch graph, and the 28 lines of E7 (vectors with two entries -3 and six entries 1), all with lambda = 3.
- d = 15: complement of the Latin square graph of the cyclic Latin square of order 6, srg(36, 20, 10, 12); d = 16: collinearity graph of W(3), srg(40, 12, 2, 4). Both lambda = 5.
- d = 17: Netto triple system on Z_19 (greaves-et-al-2014, Example 5.18).
- d = 18: the matrix F_1 of greaves-et-al-2021 (Figure 1), read from the arXiv TeX source. Their Figures 2 to 4 give three more 57-line systems.
- d = 19 to 23: all from the Witt design, with the octads generated as the lexicode of 8-subsets of {1,...,24} (as in lin-yu-2018). With f(E) = 4 e_E - 4 e_1 - e_Sigma for octads E containing 1: the 276 lines in R^23 are the 253 vectors f(E) plus e_Sigma - 4 e_1 - 8 e_i (i = 2..24); 176 of them are orthogonal to e_1 - e_2 (rank 22), and 126 of those are also orthogonal to the octad e_{2,3,4,5,9,16,19,22} (rank 21). The 90 and 72 lines are Lin and Yu's selections (orthogonality to e_1 - e_2, c_1, c_2, and e_1 - e_3 for 72).

- d = 43: Taylor's 344 lines from the unitary two-graph U(7) (`taylor-1971`, Chapter 4, Section 4). Represent GF(49) as GF(7)[i] with i squared equal to -1. Enumerate projective triples with first nonzero coordinate 1 for which the standard Hermitian self-product vanishes. Two of the 344 points are adjacent when the norm to GF(7) of their Hermitian product is 1, 2 or 4. The resulting integer matrix G = 7I + S satisfies G squared = 56G and has trace 2408, giving a positive semidefinite Gram matrix of rank 43.

- d = 2 and d = 4 (2026-12-01, by an AI agent, Claude): K_3 with lambda = 2 (three lines 60 degrees apart) and the 6-cycle with lambda = 3 (Seidel eigenvalues -3 twice, 1 three times, and 3). The 6-cycle came from an exhaustive search over the graphs on 6 vertices with integer lambda from 2 to 7.

## Not yet certified

- d = 3: the 6 diagonals of the icosahedron are at angle arccos(1/√5), and witnesses need an integer `lambda`, which certifies at most 4 lines in R^3 (see `certificates/blocked.yml`). Now certified directly in Lean 4 (`LeapsInBounds.Proofs.EquiangularLines.lower_3`).
- Upper bounds for d = 2, 3, 5, 6, 7..11, 21..43 are now certified in pure-kernel Lean 4 (`LeapsInBounds.Proofs.EquiangularLines.upper_{d}`) via Gerzon's bound, the relative bound, Neumann's odd-integer theorem, integral-free Gegenbauer P1+P3 plateau bounds (28 and 276), and a sharpened second-derived a = 1/3 bound.

## Searches

None yet. The only open constant in the table (if djaljapayan-et-al-2026 holds) is d = 42, 276 <= N(42) <= 288; 288 is the relative bound at angle arccos(1/7), so a better lower bound would need more than 276 lines at angle arccos(1/7) in R^42 (Lin and Yu found 248).
