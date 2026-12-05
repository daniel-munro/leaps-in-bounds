# Binary codes

## Certificates here

Lower bounds certified on 2026-12-04 by Claude Opus 5.5, each checked to have the record size:

- Classical codes: shortened extended Hamming codes (d = 4, n = 6-8, 13-16, 25-28), the extended Golay code and its shortenings (d = 8, n = 18-25), the first-order Reed-Muller code RM(1, 4) and its shortenings (d = 8, n = 12-16), Hadamard codes from Paley matrices of orders 12, 20, 24 and 28 (the last from the second Paley construction with q = 13) and their shortenings (A(4m, 2m) = 8m, A(4m - 1, 2m) = 4m, A(4m - 2, 2m) = 2m), and the Nordstrom-Robinson code, built as the Gray image of the octacode, and its shortenings (d = 6, n = 13-16).
- Linear codes from Grassl's tables (codetables.de): Wagner's [23, 14, 5] code, extended and shortened, for A(24, 6) and A(23, 6), and a quasi-cyclic [27, 10, 9] code, extended, for A(28, 10) and A(27, 10).
- Published constructions, extended by a parity bit where the source has odd d: Milshtein's unions of cosets (zenodo 21633500) for A(17, 4) to A(20, 4), and his listed words and their complements for A(17, 6) (milshtein-2019); Östergård's union of cosets for A(22, 10) (ostergard-2003); Ota, Osa and Harada's listed codewords (arXiv:2610.11609) for A(23, 10), A(25, 10) and A(26, 12); Laaksonen and Östergård's orbit codes (arXiv:1604.06022 v1 and v3) for A(21, 4), A(22, 4), A(24, 4) and A(24, 10), and A(23, 4) as A(24, 4) shortened, given by orbits of the subgroup fixing the first coordinate (order 1024, 160 orbits). The second generator for A(24, 4) as printed in v3 lacks the 2-cycle (23 37), which its pairing of coordinates with their complements forces; with it restored the code checks.
- A(25, 12) >= 52 from the Paley conference matrix of order 26 (over GF(25)): the rows of (J + Q)/2 and (J - Q)/2 with zero diagonals, and the all-zero and all-one words.
- Found by search here:
  - Small codes (at most 8 words, d >= 6): simulated annealing on random words, flipping bits to reduce the total shortfall of pairwise distances below d. Each took under 3 seconds.
  - A(9, 4) = 20, A(10, 4) = 40, A(11, 4) = 72 and A(12, 4) = 144: tabu search for a clique among the words of even weight (2^(n-1) vertices, joined at distance at least 4). Each took seconds to a minute.
  - Linear [18, 9, 6], [22, 12, 6] and [27, 7, 12] codes: simulated annealing on the redundancy part A of a systematic generator matrix [I | A], minimizing the sum of squared shortfalls of the codewords of weight less than d (all 2^k codewords enumerated with numpy at each step). The same search, 60,000-500,000 steps per seed, didn't find [23, 13, 6], [24, 14, 6], [27, 13, 8], [28, 14, 8], [27, 9, 10] or [28, 10, 10] within a few minutes each, though all exist.
  - A double circulant [28, 14, 8] code [I | circ(a)], by exhaustive search over the first row a (the first hit, a = 00000111010111), and its shortening, a [27, 13, 8] code, for A(28, 8) and A(27, 8).

Added on 2026-12-05 by Claude Fable 5.2 (himin397):

- A(17, 8) >= 36 from a code closed under cyclic shifts of the 17 coordinates: the all-zero and all-one words and two orbits of 17 words of weight 9. The search lists the orbits of the cyclic shift (7712), keeps those whose words are pairwise at distance at least 8 (742), and looks for compatible orbits. It takes seconds.

## Not yet certified

Upper bounds need Lean proofs. Most come from linear or semidefinite programming (Delsarte; Schrijver; Gijswijt, Mittelmann and Schrijver), whose dual solutions would have to be made exact and checked in Lean; some exact small values follow from simpler counting (the Plotkin and Johnson bounds), which could be a place to start.

Lower bounds without certificates:

- From IEEE papers that couldn't be obtained: A(21, 10) >= 42 (Kaikkonen 1989), A(26, 10) >= 384 (Elssel and Zimmermann 2005, six cosets of a linear [25, 6, 11] code, as Östergård 2005 describes it).
- A(19, 6) >= 1024 and A(20, 6) >= 2048, from Sloane, Reddy and Chen (1972), whose construction wasn't found; the best linear codes have d = 5 there, so these are nonlinear.
- Unpublished (see `certificates/blocked.yml`): Chen's codes for A(21, 6), A(25-28, 6) and A(28, 12), and van der Zee's A(26, 8) >= 4104.

## Searches

- Unions of cosets of a linear code for A(25, 6) >= 20480 and A(26, 6) >= 40960: random subcodes C of dimension 9-11 of the Golay code padded with zero coordinates, then tabu search for a clique of 20480 / 2^k (or 40960 / 2^k) syndromes, pairwise differing by a syndrome of coset weight at least 6. Five subcodes and three seeds each, 60,000 steps per seed, found nothing; the cosets of the full Golay code are all too shallow (its covering radius is 4). Better choices of C, such as those of Laaksonen and Östergård, would be the next thing to try.
- Codes closed under a cyclic permutation for A(21, 10) >= 42 (2026-12-05, Claude Fable 5.2): the orbits whose words are pairwise at distance at least 10, then an exhaustive search for compatible orbits with 42 words in all. None exists for a 21-cycle (2816 such orbits), for a 20-cycle with one fixed coordinate (316 orbits), or for a 19-cycle with two fixed coordinates (24 orbits, at most 40 words). Three 7-cycles leave 125448 orbits, which weren't searched.
- Simulated annealing on random words for A(17, 8) >= 36, A(21, 10) >= 42, A(22, 10) >= 64 and A(25, 12) >= 52: 18 seeds of 2 million steps each found nothing. Plain annealing doesn't scale to these; prescribing an automorphism group, as in the literature, is the usual way.
