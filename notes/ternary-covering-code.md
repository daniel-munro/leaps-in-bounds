# Ternary covering codes

## Certificates here

Added on 2026-12-04 by Claude Opus 5.5.

Upper bounds, each checked to have the record size:

- Classical codes: the ternary Hamming codes of lengths 4 and 13 (K3(4,1) = 9, K3(13,1) = 3^10) and the ternary Golay code (K3(11,2) = 729), and their direct sums with all of GF(3)^m (K3(5,1), K3(14,1), K3(12,2) to K3(14,2)). Direct sums with repetition codes, whose covering radius is m - ceil(m/3): K3(8,3) <= 27, K3(11,5) <= 27, K3(14,7) <= 27, K3(8,4) <= 9, K3(14,8) <= 9, K3(11,6) <= 9, and two Hamming codes for K3(8,2) <= 81.
- van Laarhoven, Aarts, van Lint and Wille's codes for K3(6,1) <= 73, K3(7,1) <= 186 and K3(8,1) <= 486, as transcribed in Florath's CoveringCodes library (florath-2026). The paper itself wasn't read.
- Simulated annealing on the codewords (pick an uncovered word, move a random codeword into its ball, Metropolis on the number of uncovered words), each in seconds: K3(3,1) <= 5, K3(5,2) <= 8, K3(6,2) <= 17, K3(7,2) <= 34, K3(6,3) <= 6, K3(7,3) <= 12. The same search found K3(6,1) <= 73 in about a minute.
- The matrix method: unions of cosets of a linear code, given as a set S of M syndromes and an r x n parity-check matrix H, such that every syndrome is a syndrome of S plus a sum of at most R multiples of columns of H. Simulated annealing over both S and the columns of H, minimizing the number of syndromes not covered, with r chosen so that the record is M * 3^(n-r): K3(10,1) <= 3645 (r = 4, M = 5), K3(11,3) <= 243 (r = 6, M = 1), K3(9,4) <= 18 (r = 7, M = 2), K3(10,4) <= 36 (r = 8, M = 4), K3(11,4) <= 81 (r = 7, M = 1), K3(9,5) <= 6 (r = 8, M = 2), K3(12,5) <= 54 (r = 9, M = 2), K3(14,5) <= 243 (r = 9, M = 1), K3(14,6) <= 81 (r = 10, M = 1). The search also found K3(8,1) <= 486 (r = 4, M = 6). Each took seconds to a few minutes; the cost is recomputed from scratch at each step, so it slows down for r >= 9.

Lower bounds in Lean (`formal/LeapsInBounds/Proofs/TernaryCoveringSphere.lean`): the sphere-covering bound, exact for the perfect codes, K3(4,1) >= 9, K3(13,1) >= 59049 and K3(11,2) >= 729; and K3(3,1) >= 5 (`TernaryCoveringThreeOne.lean`), both following Florath's library.

## Not yet certified

- Upper bounds from the literature with no published code that could be read: K3(9,1) <= 1269 (Di Pasquale and Östergård), K3(11,1) <= 9477 and K3(12,1) <= 27702 (Östergård 1994), K3(9,2) <= 219, K3(9,3) <= 54 and K3(13,5) <= 108 and the other Östergård and Hämäläinen-Rankinen codes, K3(10,2) <= 555 (Bertolo, Östergård and Weakley). These papers are in Elsevier and Wiley journals that couldn't be read here; their codes would probably check quickly.
- Website-only codes, now offline (see `certificates/blocked.yml`): Rivas Soriano's K3(12,3) <= 657 and K3(13,4) <= 335, and Bertolo, Di Pasquale and Santisi's K3(10,3) <= 105 and K3(12,4) <= 175.
- Lower bounds other than the four above. Most come from counting arguments (Habsieger, Haas, the improved sphere-covering bound) that could be formalized, from exhaustive searches (Kéri and Östergård), or from semidefinite programming (Gijswijt and Polak 2025, solved numerically, so a rigorous version would need exact dual solutions).

## Searches that fell short

- Matrix method for R = 1, annealing over S and H as above: K3(9,1) <= 1269 (r = 6, M = 47), K3(11,1) <= 9477 (r = 5, M = 13), K3(12,1) <= 27702 (r = 6, M = 38) and K3(7,1) <= 186 (r = 6, M = 62) got stuck at 56, 12, 32 and 57 uncovered syndromes over tens to hundreds of restarts of 10^5 to 3 * 10^5 steps (an hour each). The records may use other structures; other values of r weren't tried.
- Matrix method for larger R, 20 restarts of 2 * 10^4 to 3 * 10^4 steps: K3(14,3) <= 2187 (r = 7, M = 1, best 76 uncovered; r = 8, M = 3, worse), K3(14,4) <= 729 (r = 8, M = 1, best 8), K3(13,3) <= 1215 (r = 8, M = 5, best 120), K3(9,3) <= 54 (r = 6, M = 2, best 6; r = 7, M = 6, best 18), K3(10,3) <= 105 (r = 9, M = 35, best about 770), K3(10,5) <= 12 (r = 9, M = 4, best 68). K3(12,6) <= 18 and K3(13,5) <= 108 (r = 10) were too slow to finish a restart, and K3(12,7), K3(13,6), K3(13,7) (r = 11, 12), K3(12,3) and K3(10,2) weren't tried. A faster incremental cost would help.
- Simulated annealing on the codewords for K3(9,3) <= 54 and K3(10,3) <= 105 (3 * 10^7 steps per seed) ended with hundreds of words uncovered; nor did it, with moves of single coordinates added, for K3(9,5) <= 6 at 2 * 10^4 steps. Picking a random codeword to move is too blunt for these sizes.
- Amalgamated direct sums (K3(n1 + n2 - 1, R1 + R2) <= K3(n1,R1) K3(n2,R2) / 3), which by size alone would give most of the R >= 3 records from smaller codes, failed for every choice of coordinates and relabeling tried, with the Hamming code of length 4, the codes for R = 0 and the three-word repetition codes as one factor. Ternary codes are often not normal, which the construction needs; normal codes for the other factor would have to be found first.
