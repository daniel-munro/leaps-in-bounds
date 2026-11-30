# Book Ramsey numbers

## Circulant, Abelian Cayley, and two-block circulant searches (2026-11-30)

Searched the 14 pairs `(m, n)` with `m <= n <= 11` whose lower bounds were blank in Table IXa of `ejc-ds1-small-ramsey-numbers` (revision #18). Letting `L_mono(m, n)` denote the lower bound implied by monotonicity from recorded bounds (`max(R(B_{m-1}, B_n), R(B_m, B_{n-1}))`), a graph on `V >= L_mono(m, n)` vertices avoiding `B_m` and `B_n` in the complement gives a non-trivial lower bound `R(B_m, B_n) >= V + 1`.

1. **Exhaustive 1-block circulant search on `Z/VZ`:**
   Enumerated all symmetric connection sets `S = -S` in `Z/VZ` for `V <= 37` (at most `2^18` candidates per order, seconds in Python).
   - Improved over monotonicity for four pairs:
     - `R(B_3, B_8) >= 22` (`V = 21`, beats `21`; no circulant exists at `V = 22`),
     - `R(B_3, B_9) >= 23` (`V = 22`, beats `22`; no circulant exists at `V = 23`),
     - `R(B_5, B_11) >= 30` (`V = 29`, beats `29`; no circulant exists at `V = 30`),
     - `R(B_6, B_11) >= 31` (`V = 30`, beats `29`; no circulant exists at `V = 31`).
   - Also found `R(B_6, B_10) >= 30` (`V = 29`, no 1-block circulant at `V = 30`), superseded below by a two-block construction at `V = 30`.
   - No 1-block circulant graph exists at `V = L_mono(m, n)` for `(3, 10)` (`V = 25`), `(3, 11)` (`V = 28`), `(4, 8)` (`V = 22`), `(4, 10)` (`V = 27`), `(4, 11)` (`V = 28`), `(5, 8)` (`V = 25`), `(5, 10)` (`V = 29`), `(6, 9)` (`V = 29`), or `(8, 11)` (`V = 37`).

2. **Abelian Cayley graphs:**
   Exhaustive search over symmetric connection sets on non-cyclic Abelian groups including `(Z/5Z)^2` (`V = 25`), `(Z/3Z)^3` (`V = 27`), `(Z/2Z)^5` (`V = 32`), and `Z/4Z x Z/8Z` (`V = 32`) found no additional improvements beyond the 1-block circulant bounds above.

3. **Two-block circulant search on `Z/LZ x {0, 1}`:**
   Hill-climbing with random restarts over symmetric intra-block sets `S_0, S_1` and arbitrary cross-block sets `B` broke past the 1-block circulant barrier in two cases:
   - `R(B_4, B_8) >= 23` (`L = 11, V = 22`, beats `22`; no solution found at `L = 12`),
   - `R(B_6, B_10) >= 31` (`L = 15, V = 30`, beats `29` by `+2`).
   Quick runs (40 restarts x 1500 steps) found nothing at `L = 11` for `(3, 8)`, `L = 13` for `(3, 10)` and `(5, 8)`, `L = 15` for `(5, 10)`, or `L = 16` for `(6, 11)`.

## Promising next steps

- General (non-circulant) tabu search or SAT solving on `V = 22` for `(3, 8)`, `V = 25` for `(3, 10)` and `(5, 8)`, and `V = 27` for `(4, 10)`.
- Three-block circulant or non-Abelian Cayley constructions for orders `24, 27, 28, 32`.
