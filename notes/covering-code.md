# Covering codes

Constants are `covering-code-{q}-{n}-{R}`, written Kq(n,R) here.

## Published codes

- Rivas Soriano's codes, behind K3(12,3) <= 657, K3(13,4) <= 335 and quaternary and quinary records, were on the QuiniWin site, and those of Bertolo, Di Pasquale and Santisi on toto1x2.it. Both sites are offline, and the Wayback Machine doesn't have the codes. Others are known only from Kéri's tables.
- The records for lower bounds that aren't proved here come from counting arguments (Habsieger, Haas), which could be formalized, from exhaustive searches (Kéri and Östergård), or from semidefinite programming (Gijswijt and Polak 2025), solved numerically, so a rigorous version needs exact dual solutions. Hashimoto (`hashimoto-2026-covering-codes`) publishes exact rational ones (doi:10.5281/zenodo.24867132), which haven't been checked here.

## Constructions that failed

- Amalgamated direct sums (K3(n1 + n2 - 1, R1 + R2) <= K3(n1,R1) K3(n2,R2) / 3), which by size alone would give most of the R >= 3 records from smaller codes, failed for every choice of coordinates and relabeling tried, with the Hamming code of length 4, the codes for R = 0 and the three-word repetition codes as one factor. Ternary codes are often not normal, which the construction needs; normal codes for the other factor would have to be found first.
- In Theorem 13 of the blockwise paper (the sum over the classes of two codes), which gives K3(14,3) <= 2187 and K3(14,4) <= 729 with the Golay code as code B, swapping the roles (the punctured Golay code as A and the Hamming or repetition code as B) found no assignment of classes that works. Neither did their amalgamated direct sums with the Golay code.
- An exhaustive matrix-method search, with H = [I | A] and A enumerated as a multiset of rows up to sign, finds no K3(9,3) <= 54 code that is a union of two cosets of a [9,3] code (r = 6, M = 2): all 27,132 matrices fail. A CP-SAT model of the K3(9,3) blockwise form (2187 Boolean variables, the 2916 covering clauses for the four distance profiles of y, and at most 18 words) returned no answer in 25 minutes on 10 workers.
- Dropping GF(4)-linearity for F_2-additive codes, to allow any power of 2 as the coset size, consistently did worse than GF(4)-linear codes: for K4(10,3) <= 768 it left 36 uncovered syndromes against 1.
- Taking a union of cosets that nearly covers and adding words greedily for the holes didn't pay: the holes left after using up the allowed words ranged from tens to hundreds (K2(18,2) <= 2816, K2(20,4) <= 496, K5(7,2) <= 375, K5(7,3) <= 75, K5(8,4) <= 50).
- Codes constant on two to four blocks of coordinates found nothing for the open binary cells from K2(13,1) to K2(22,2). Exact solving on three-block partitions, and a few four-block ones, showed that none gives K4(10,6) <= 15 or K4(11,7) <= 10.

## Prescribed symmetry

Exact solving (CP-SAT) over unions of orbits proved that no code of these sizes is invariant under the groups tried, though codes of some of these sizes exist:

- K2(13,1) <= 704: PGL(3,3) permuting coordinates, on 15 and 30 orbits
- K2(14,2) <= 248 and K2(15,3) <= 112: cyclic and dihedral groups on the coordinates, combined with complementing or the Frobenius map
- K4(7,2) <= 128, K4(8,3) <= 96 and K4(8,4) <= 27: cyclic, dihedral or affine groups on the coordinates, combined with shifts or multiplications of the symbols
- K5(8,2) <= 1625 and K5(8,3) <= 325: a cyclic group on three coordinates, with or without negation

Without symmetry the same models timed out.

## Local search

- Annealing that picks a random codeword to move is too blunt from about 50 words: K3(9,3) <= 54, K3(10,3) <= 105, K3(10,5) <= 12 and K3(11,5) <= 27 all of which exist, were left with tens to hundreds of uncovered words after 10^6 to 3 * 10^7 steps. Moving words near an uncovered one is much better.
- Below the records, nothing came of K3(9,4) with 17 words, K3(10,4) with 35, K3(12,6) with 17, K2(14,4) with 27 (3 words uncovered at best), K2(16,5) and K2(18,6) with 28, K2(18,5) with 63 or K2(20,8) with 12, in minutes to hours each.
- Breaking ties between equally good moves by a second objective made plateaus worse, not better. Crossing over two near-solutions got back to the same plateau, no lower.

## Matrix method

Searching for a matrix with r rows and M syndromes, which gives a union of M cosets of a linear code. Fewest uncovered syndromes at which the searches stopped, for sizes that weren't reached this way (minutes to an hour each, so a longer or better search may still succeed):

| Target | Uncovered syndromes |
| --- | --- |
| K2(18,2) <= 2816 | 5 (r = 11, M = 22) |
| K2(17,3) <= 312 | 27 (r = 14, M = 39) |
| K3(12,4) <= 162 | 4 (r = 8, M = 2) |
| K4(8,3) <= 96 | 4 (additive, r = 11, M = 3) |
| K4(7,1) <= 992 | 5 (additive, r = 9, M = 31) |
| K4(8,1) <= 3456 | 11 (additive, r = 9, M = 27) |
| K5(9,3) <= 1125 | 16 (r = 6, M = 9) |
| K5(9,4) <= 225 | 19 (r = 7, M = 9) |

For most binary cells with n >= 19 and R >= 4, and quaternary ones with n >= 10, the searches stopped much further away.

## Exhaustive searches for lower bounds

These ran outside Lean, and show what a further search doesn't have to repeat:

- **K3(7,3), 11 words:** no covering code has two columns with a cell whose row sets are disjoint and have total size at most 7. Codes with no such cell come from 2,874 seven-cliques of partitions of the rows, and each misses at least 198 words. ([Reduction and replay](https://github.com/cyanseek/ternary-covering-code-7-3/blob/0786d9b35a1a9e6f6f5f53480ad2c765ddcb1f20/docs/EMPTY_CELL_SEARCH.md)) The fewest words that 11 can miss is six, in four isometry classes. ([Search](https://github.com/cyanseek/ternary-covering-code-7-3/blob/02061517c85eed747f9071a21f85aeeb031790ed/docs/GLOBAL_PLATEAU.md))
- **K3(6,2), 16 words:** excluded by erasing one coordinate that has a rare symbol, about a minute on one core. ([Search](https://github.com/cyanseek/ternary-covering-code-6-2/blob/9e72582d0d008381bef25500918ddf0fddbaae0f/docs/SLICE_SEARCH.md))
- **K3(10,5), 11 words, and K3(9,4), 13 words:** excluded by covers with balls of mixed radius, about 11 minutes on one core. **Pitfall:** when a column is deleted, some large balls on the remaining coordinates can shrink, so each count has to survive every deletion. ([Search and controls](https://github.com/cyanseek/leaps-in-bounds/tree/2e87fc5074d17fa6fdc4b62ab27354f3a1fab356/replay/mixed-radius))
