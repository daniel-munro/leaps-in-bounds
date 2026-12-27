# Van der Waerden numbers

## Where constructions stop

- No plain Rabung prime (`m = 1`) gets close for 3 colors: the best for `W(3,5)` is `p = 241` (964 integers), and for `W(3,7)` it's `p = 7309` (43854).
- The window filter fails more often as `p` grows: the expected number of bad windows is about `p r^(1 - k)`, so a prime passes with probability about `exp(-p r^(1 - k))`. At a budget of `r n^2 = 3.6 * 10^13` this is hopeless for W(4,8) (about 26 bad windows expected), W(5,7) (29) and W(6,7) (9), which need products truncated from a base coloring instead.
- Zipped Rabung colorings for 9 colors, every prime `p = 1 mod 9`, zip factor `m <= 6` and offsets `s` with `m p <= 420`: no candidate passed with the multiples of `p` uncolored, so this construction doesn't get near W(9,3) > 763.
- In a truncated product, greedy extension at the cut end can go on for a whole block or more, since the base coloring continues. It isn't worth it when the size is capped by the checker anyway.
- W(4,6): Xu's recursion with `p = 139` gives 157210, plus 1 by greedy extension at the end. The value 157349 is `139 * 1132 + 1`: Monroe's Table 2 gives it as `1,132 x 139`, using W(2,6) = 1132 where Xu's theorem uses W(2,6) - 1, so it looks like an arithmetic slip rather than a construction (Monroe's v6 gave 157210 instead, and the W(4,6) method is blank in v7). Plain Rabung with `p = 31469` fails for W(4,6).
- W(5,5): `blankenship-c-t-2018` with `p = 5` from W(4,5) >= 17706 gives 88526 (greedy extension added nothing), and extending it greedily with a sixth color gives 88534 for W(6,5). The records 98742 and 98755 (`komkov-2016`) fit neither `value - 2 = (k - 1) m p` with `r | p - 1` nor the known product constructions, and no construction is known.

## Checker budget

- **Time:** the checker's work grows like `r n^2` and doesn't depend on `k`, at about `3 * 10^10` per second on an otherwise idle laptop, and 2 to 3 times slower under heavy load. So an hour allows `r n^2` of about `3.6 * 10^13` with some margin: `n` about 3.46M for 3 colors and 2.45M for 6. Extrapolating from a few hundred differences came out 30% low for a run of 5.3 hours.
- **Checking by modulus** (`modulus: q`, see `certificates/README.md`) avoids this for colorings with block structure. With `q` the block length of a product, or the product of several, the cost is a test on the residues plus one pass over the base, so a long base is the whole cost: `q = 7` on a base of 2284752 integers took 10 minutes, and `q = 4319 = 7 x 617`, reaching down to that base's own product, took under a second. For plain Rabung colorings the test on the residues dominates (25 minutes at `q = 1860373`).
- **Size:** the reader refuses more than 200 MB uncompressed, which leaves out products of `6 * 10^8` integers and more.
- **Pitfall:** running several `verify_certificates.py` processes at once loses manifest entries: each reads `certificates/verified.yml` when it starts and writes the whole file when it ends, so the last to finish drops entries the others recorded in between. Run one at a time, with `--jobs`.

## Cyclic colorings for 3-term progressions

- Requiring no monochromatic progression mod 85 makes W(5,3) >= 171 easy for tabu search. On the interval instead, the search found a 5-coloring of 120 integers but none of 125 in 15 minutes, and Blankenship's product with `p = 3` gives only 79.
- Cyclic lengths behave irregularly with the same search: 5 colors work on `Z_85` but not on `Z_83`, `Z_87`, `Z_89` or `Z_91` (4 to 8 restarts of 3 to 5 million moves each, stalling at 21 or more conflicts), nor on `Z_86` with antipodal points also required to differ. 6 colors work on `Z_111` (222 integers, below the record) but not on `Z_95`, `Z_101`, `Z_105`, `Z_107`, `Z_109` or `Z_113` (4 to 18 conflicts left). 7 colors didn't work on any of 9 lengths tried between `Z_171` and `Z_195` (16 or more conflicts left).
- None of 12 colorings of `Z_85` found this way extends beyond 170 integers at either end, in any rotation or reflection.
- **Min-conflicts tabu at larger moduli** (C, incremental counts of monochromatic 3-APs through each point, best non-tabu move over all conflicting points): solves 5 colors on `Z_85` in 0.05 s, but in 100 s per run it left 60 conflicts on `Z_381` and 122 on `Z_383` with 9 colors, 29 on `Z_173` with 7 colors and 36 on `Z_267` with 8 colors (one seed each). A WalkSAT-style variant (random conflicting AP, best move among its three points, 5 or 15 % random moves) was worse on `Z_173` (48 and 55 conflicts after 60 s). The `Z_381` run was at the right modulus for Heule's W(9,3) > 763 coloring and just didn't find it.
- **SAT** (CaDiCaL 1.9.5 through PySAT, direct encoding, first integer's color fixed) on the cyclic problem is weaker than the tabu search: it didn't find the `Z_85` coloring in 2 minutes, and decided nothing in 15 minutes each for 5 colors on `Z_86`, `Z_87`, `Z_89`, `Z_91` or 6 colors on `Z_113`, `Z_115`. It settles small cases at once: 4 colors on `Z_37` is SAT and on `Z_38` UNSAT (11 s). On the interval it didn't find a 4-coloring of 75 integers in 4 minutes. With the reflection `c(x) = c(-x)` imposed, 5 colors on `Z_85` is UNSAT in 1 s (for odd `m` the reflection forces `c(0)` to differ from every other color, since `{-d, 0, d}` is a progression), so that symmetry is the wrong one for odd moduli; without it, CaDiCaL didn't finish in 240 s.
- **W(6,3):** the `blankenship-c-t-2018` construction with `p = 3` on 4-colorings of 75 integers can't be extended by one integer at either end for any of 276 base colorings (doubled cyclic colorings of `Z_37` plus one integer): the new integer can only take a color shared by two residue classes, and all 1.2 million pairs of base colorings and color classes block it.

## Pitfalls in published values

- The caption of `heule-2017`'s Figure 15 has a typo, "W(9,3,783)": the cycle printed there gives 763. The coloring doesn't extend by one integer at either end.
- Rabung 1979's W(2,11) > 196811 was misreported (Rabung and Lotts 2012).
- Landman and Robertson's book has W(3,5) > 1209 (1st ed. Table 2.2 writes >= 1210), which matches nothing in Rabung (W(3,5) > 965) and which Herwig et al. and SAT@Delft call untraceable; treated as an error. The 1st edition (2004) mostly writes Rabung's `W > n` as `W >= n`.
- Early bounds for 8 to 10 colors (Monroe arXiv:1603.03301 v1 to v3, Table 1: W(8,3) > 83, W(7,4) > 5800) are below what monotonicity (`W(r+1,k) > W(r,k)`) already gives from fewer colors.
- Blankenship et al.'s Figure 1 has a 7- to 9-color table in every arXiv version; some of its entries are taken as errors (see the source's notes).
- Pouly's Rabung atlas (github.com/Vulkin-prog/rabung-atlas32) has rows for lengths 3 to 11, but they're plain Rabung lengths, at or below the records.
