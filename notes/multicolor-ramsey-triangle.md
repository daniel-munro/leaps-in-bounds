# Multicolor Ramsey numbers for triangles

For `k <= 4` Schur colorings fall short: `S(3) = 13` and `S(4) = 44` give only 15 and 46. Cyclic colorings (symmetric sum-free partitions of `Z_N \ {0}`) don't help for `k = 4` either: an exhaustive backtracking search (a few seconds in Python) finds none for `N = 49` or `N = 50`.

- Chung's recurrence `R_k(3) >= 3 R_{k-1}(3) + R_{k-3}(3) - 3` with the same block structure might beat the Schur bounds for some `k`, though for `k >= 5` it gives far less than the Schur constructions (Exoo noted it gives only `R_6(3) >= 500`).
- Improving `R_4(3) >= 51` is believed hard: it can't be done with group partitions into symmetric product-free sets (see the survey, section 6.1.1).
