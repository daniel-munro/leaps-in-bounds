# Book Ramsey numbers

## Multi-orbit circulant, SAT, and non-Abelian Cayley searches (2026-11-30)

Searched the 14 off-diagonal pairs `(m, n)` with `m <= n <= 11` whose lower bounds were blank in Table IXa of `ejc-ds1-small-ramsey-numbers` (revision #18), plus `(7, 9)` which had no machine-checkable witness recorded. Letting `L_mono(m, n)` denote the lower bound implied by monotonicity from recorded bounds (`max(R(B_{m-1}, B_n), R(B_m, B_{n-1}))`), a graph on `V >= L_mono(m, n)` vertices avoiding `B_m` and `B_n` in the complement gives `R(B_m, B_n) >= V + 1`.

1. **Exhaustive 1-block circulant and Abelian Cayley searches:**
   - Enumerated all symmetric connection sets `S = -S` in `Z/VZ` for `V <= 37`, establishing `R(B_3, B_8) >= 22` (`V = 21`, no circulant at `V = 22`).
   - Initial 1-block circulant bounds at `(3, 9)` (`23`), `(5, 11)` (`30`), and `(6, 11)` (`31`) were all superseded by the multi-orbit and non-Abelian constructions below.
   - Exhaustive search over non-cyclic Abelian groups `(Z/5Z)^2`, `(Z/3Z)^3`, `(Z/2Z)^5`, and `Z/4Z x Z/8Z` gave no improvements beyond 1-block circulants.

2. **Multi-block circulant tabu search (`k` orbits over `Z/LZ`):**
   - Two-block (`k = 2`) and four-block (`k = 4`) bit-parallel tabu search broke past the 1-block circulant UNSAT barriers across six pairs, four of them reaching within `1` of the 1978 Rousseau-Sheehan upper bound:
     - `R(B_3, B_9) >= 25` (`2 x 12 = 24` vertices; Rousseau-Sheehan upper bound `26`),
     - `R(B_4, B_11) >= 29` (`4 x 7 = 28` vertices; upper bound `32`),
     - `R(B_5, B_8) >= 27` (`2 x 13 = 26` vertices; upper bound `28`),
     - `R(B_6, B_9) >= 31` (`2 x 15 = 30` vertices; upper bound `32`),
     - `R(B_6, B_10) >= 31` (`2 x 15 = 30` vertices; upper bound `34`),
     - `R(B_6, B_11) >= 35` (`2 x 17 = 34` vertices; upper bound `36`).

3. **CaDiCaL SAT with multi-orbit and fixed-apex ansatze:**
   - For `(4, 8)` at `V = 24`, CaDiCaL proved both 1-block `Z/24Z`, 2-block `2 x Z/12Z`, and 3-block `3 x Z/8Z` ansatze UNSAT, then found a valid 4-block `4 x Z/6Z` witness giving `R(B_4, B_8) >= 25` (upper bound `26`).
   - For `(5, 10)` at prime order `V = 29` (where 1-block `Z/29Z` is UNSAT), adding `2` fixed apex vertices to `3` orbits of `Z/9Z` (`3 x 9 + 2 = 29`) yielded `R(B_5, B_10) >= 30` via CaDiCaL SAT (upper bound `32`).

4. **Non-Abelian Cayley graphs (semidirect products and dihedral groups):**
   - Switching from Abelian groups to non-Abelian groups unlocked three further witnesses where cyclic and Abelian Cayley graphs failed:
     - `R(B_3, B_11) >= 28` (`V = 27`, Cayley graph on `Z/9Z rtimes_4 Z/3Z`; upper bound `30`),
     - `R(B_5, B_11) >= 31` (`V = 30`, Cayley graph on the dihedral group `D_15`; upper bound `34`),
     - `R(B_7, B_9) >= 33` (`V = 32`, Cayley graph on `Z/4Z rtimes_3 Z/8Z`, first machine-checkable witness matching the literature bound `33`).

## Block-circulant tabu search over all 65 constants (2026-12-01)

An AI agent (Claude) searched every `(m, n)` with `m <= n <= 11`, from the upper bound minus one downwards, with three searches, each minimising the total excess of common neighbours (or common non-neighbours) over all pairs of vertices:

- **Circulant graphs, exhaustively**, on `Z_v` for `v = 5..43`. Enough for every `R(B_1, B_n)` and the Paley cases; elsewhere 1 to 4 short of the records.
- **Tabu search over all graphs** (single edge flips). Matches the records up to about 28 vertices, such as every `R(B_2, B_n)` and `R(B_3, B_n)` for `n <= 7`.
- **Tabu search over block-circulant graphs**: `b` blocks of `k` vertices, each rotated by `Z_k`, plus 0 to 2 fixed vertices joined to all or none of each block, one variable per edge orbit (at most 200 variables), trying every decomposition `v = bk + f`, fewest variables first. Two blocks give most of the records from 22 vertices up; `(4, 6)` came from 3 blocks of 7 and `(7, 10)` from 5 blocks of 7.

Together these matched the lower bound in the history for all 51 constants that had one, and witnesses for those without a certificate yet were submitted. They also gave `R(B_6, B_10) >= 33` from 4 blocks of `Z/8Z` (upper bound `34`), above the two-block `31` above, independently reproducing the 4-block `Z/8Z` witness already certified by yowayani517 (#158).

No witness one above a record was found for the six constants with a gap of 1 to their upper bound in the literature: `(4, 7)` on 22 vertices, `(5, 7)` on 25, `(4, 9)` on 27, `(7, 9)` on 33, `(7, 11)` and `(8, 10)` on 37 (two runs with different seeds, up to 12000 moves and 16 restarts per decomposition; the best for `(4, 7)` left 3 violated units).

## SAT over symmetric ansatze at `upper - 1` (2026-12-01)

For the twelve pairs one below their upper bound (the six with a gap of 1 above, and `(3, 9)`, `(4, 8)`, `(5, 8)`, `(6, 9)`, `(6, 10)`, `(6, 11)`), CaDiCaL 1.9.5 (through PySAT) was run on the graphs with `upper - 1` vertices that are invariant under a given group: one variable per edge orbit, and the two conditions encoded with sequential counters for one representative of each orbit of vertex pairs. Ansatze: block-circulant with `b` blocks of `Z/kZ` (`k >= 3`) plus 0 to 2 fixed vertices; the same with every block also reflected (`x -> -x`); and Cayley graphs of `Z/aZ x Z/bZ` and of the semidirect products `Z/aZ rtimes_r Z/bZ` (dihedral groups included). Each ran for at most 180 s. The encoder agrees with the exhaustive circulant search on 25 cases and with the `(4, 8)` results at 24 vertices above.

No witness was found: 164 of the 220 ansatze are UNSAT and 56 timed out. `k x b + f` below means `b` blocks of `Z/kZ` plus `f` fixed vertices, and `r` marks the reflected version.

| Pair | Vertices | UNSAT | Timed out |
| --- | --- | --- | --- |
| (4, 7) | 22 | 17 of 19 | `4x5+2`, `3x7+1` |
| (5, 7) | 25 | 15 of 19 | `5x5+0`, `4x6+1`, `3x8+1`, `3x8+1 r` |
| (3, 9) | 25 | 16 of 19 | `5x5+0`, `4x6+1`, `3x8+1` |
| (4, 8) | 25 | 16 of 19 | `5x5+0`, `4x6+1`, `3x8+1` |
| (4, 9) | 27 | 15 of 18 | `5x5+2`, `3x9+0`, `3x9+0 r` |
| (5, 8) | 27 | 15 of 18 | `5x5+2`, `3x9+0`, `3x9+0 r` |
| (6, 9) | 31 | 11 of 16 | `6x5+1`, `5x6+1`, `5x6+1 r`, `3x10+1`, `3x10+1 r` |
| (7, 9) | 33 | 11 of 16 | `11x3+0`, `8x4+1`, `4x8+1`, `3x11+0`, `3x11+0 r` |
| (6, 10) | 33 | 11 of 16 | `11x3+0`, `8x4+1`, `4x8+1`, `3x11+0`, `3x11+0 r` |
| (6, 11) | 35 | 11 of 16 | `7x5+0`, `5x7+0`, `5x7+0 r`, `3x11+2`, `3x11+2 r` |
| (7, 11) | 37 | 13 of 22 | `9x4+1`, `7x5+2`, `6x6+1`, `6x6+1 r`, `5x7+2`, `5x7+2 r`, `4x9+1`, `3x12+1`, `3x12+1 r` |
| (8, 10) | 37 | 13 of 22 | `9x4+1`, `7x5+2`, `6x6+1`, `6x6+1 r`, `5x7+2`, `5x7+2 r`, `4x9+1`, `3x12+1`, `3x12+1 r` |

So every Cayley graph of these groups, every circulant, and every block-circulant graph with two blocks (plus 0 to 2 fixed vertices) is excluded at `upper - 1`; what's left are the ansatze with three or more blocks listed above, and graphs without such symmetry. These UNSAT results aren't certificates: an upper bound needs a Lean proof.

The same search, one vertex above the current lower bound, for eight more pairs also found no witness: 122 of 160 ansatze are UNSAT and 38 timed out.

| Pair | Vertices | UNSAT | Timed out |
| --- | --- | --- | --- |
| (3, 8) | 22 | 18 of 19 | `3x7+1` |
| (3, 10) | 25 | 15 of 19 | `5x5+0`, `4x6+1`, `3x8+1`, `3x8+1 r` |
| (3, 11) | 28 | 17 of 21 | `7x4+0`, `4x7+0`, `3x9+1`, `3x9+1 r` |
| (4, 10) | 28 | 17 of 21 | `7x4+0`, `4x7+0`, `3x9+1`, `3x9+1 r` |
| (4, 11) | 29 | 12 of 16 | `7x4+1`, `4x7+1`, `3x9+2`, `3x9+2 r` |
| (5, 10) | 30 | 19 of 27 | `10x3+0`, `7x4+2`, `6x5+0`, `5x6+0`, `5x6+0 r`, `4x7+2`, `3x10+0`, `3x10+0 r` |
| (5, 11) | 33 | 11 of 16 | `11x3+0`, `8x4+1`, `4x8+1`, `3x11+0`, `3x11+0 r` |
| (8, 11) | 38 | 13 of 21 | `19x2+0`, `9x4+2`, `6x6+2`, `6x6+2 r`, `4x9+2`, `4x9+2 r`, `3x12+2`, `3x12+2 r` |

In particular `(3, 10)` stays at its monotonicity baseline: no circulant, two-block or Cayley witness exists on 25 vertices. Since `R(B_5, B_11) >= 33`, the `(5, 11)` row is also a search at `upper - 1`, like those in the first table.

## Remaining open blank cells in Table IXa (`n <= 11`)

- Only one of the 14 blank lower-bound cells in Table IXa (`n <= 11`) remains at its monotonicity baseline: `(3, 10)` (`L_mono = 25`, now with a witness; the searches above found nothing on 25 vertices). `(4, 10)` now has `R(B_4, B_10) >= 28` (27-vertex 3-block circulant over `Z/9Z`, found with a tabu search; upper bound `30`), and `(8, 11)` has `R(B_8, B_11) >= 38` (37-vertex witness; upper bound `40`). `(7, 10)` and `(7, 11)` aren't blank: `R(B_7, B_10) = 36` (Nikiforov and Rousseau 2004) and `R(B_7, B_11) >= 37` are already recorded.
- Six pairs `(3, 9)`, `(4, 8)`, `(5, 8)`, `(6, 9)`, `(6, 10)` and `(6, 11)` now sit at `upper - 1`; any further `+1` lower-bound construction or matching `upper - 1` UNSAT proof would determine the exact book Ramsey number.
