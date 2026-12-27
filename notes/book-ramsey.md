# Book Ramsey numbers

## Lower bounds: block-circulant and Cayley graphs

- **One-block circulants, exhaustively:** all symmetric connection sets `S = -S` in `Z/VZ`, for `V = 5..43`. This is enough for every `R(B_1, B_n)` and the Paley cases; elsewhere it falls 1 to 4 short of the records. `R(B_3, B_8) >= 22` comes from `V = 21`, with no circulant at `V = 22`. Graphs with several circulant blocks do better.
- **Non-cyclic Abelian groups:** exhaustive search over `(Z/5Z)^2`, `(Z/3Z)^3`, `(Z/2Z)^5` and `Z/4Z x Z/8Z` gave nothing beyond one-block circulants.
- **Tabu search over block-circulant graphs:** no witness one above the known lower bound was found for the six pairs at gap 1 to the literature upper bound: `(4, 7)` on 22 vertices, `(5, 7)` on 25, `(4, 9)` on 27, `(7, 9)` on 33, `(7, 11)` and `(8, 10)` on 37 (two runs with different seeds, up to 12000 moves and 16 restarts per decomposition; the best for `(4, 7)` left 3 violated units).

### Systematic runs at `upper - 1` and one above the lower bound

CaDiCaL 1.9.5 (through PySAT) on the graphs with a given number of vertices invariant under a group: one variable per edge orbit, and the two conditions encoded with sequential counters for one representative of each orbit of vertex pairs. Ansatze: block-circulant with `b` blocks of `Z/kZ` (`k >= 3`) plus 0 to 2 fixed vertices; the same with every block also reflected (`x -> -x`); and Cayley graphs of `Z/aZ x Z/bZ` and of the semidirect products `Z/aZ rtimes_r Z/bZ` (dihedral groups included). Each ran for at most 180 s. The encoder agrees with the exhaustive circulant search on 25 cases.

No witness was found at `upper - 1` for twelve pairs: 164 of the 220 ansatze are UNSAT and 56 timed out. `k x b + f` below means `b` blocks of `Z/kZ` plus `f` fixed vertices, and `r` marks the reflected version.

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

The same search one vertex above the known lower bound, for eight more pairs, also found no witness: 122 of 160 ansatze are UNSAT and 38 timed out.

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

In particular for `(3, 10)` no circulant, two-block or Cayley witness exists on 25 vertices, so it stays at its monotonicity baseline `L_mono = 25`. The `(5, 11)` row was a search at `upper - 1`.

### Further exhaustive searches

All exhaustive enumerations below were written in Bend 2 and cross-checked byte-for-byte against compiled Lean 4, on 3 CPU threads. None produced a witness improving an open cell.

- **Direct circulant and 2-block sweeps, and unrestricted simulated annealing, at 22, 24 and 25 vertices.** Exhaustive enumeration gave 0 hits for `(4, 7)` at `v = 22` (`C1`: `2,048` graphs; canonical `C2`: `99,264` = `2,097,152` raw, `6.5 ms`), `(4, 8)` at `v = 24` (`C1`: `4,096`; canonical `C2`: `732,160` = `16,777,216` raw, `25.9 ms`, independently confirming the `Z/24Z` and `2 x Z/12Z` UNSAT results above) and `(4, 8)` at `v = 25` (`C1`: `4,096`, `1.2 ms`). Unrestricted guided Metropolis simulated annealing (3 seeds x 60 s each, `155M` to `204M` moves per run) also returned 0 of 3 on all three (best energies `13`, `22` and `60`).
- **Non-metacyclic and transitive group actions (`303,200` unique graphs across 12 open cells).** Exhaustive search over 11 untried actions (21 open runs, `739,456` evaluations, `33 ms` total in Bend 2 and `216 ms` in Lean 4) found 0 hits: `F_21 + 1` (`v = 22`, `2,048` graphs) on `(3, 8)` and `(4, 7)`; `SL(2, 3) + 1` (`8,192`), `A_4 x Z/2Z + 1` (`65,536`) and `S_4 + 1` (`131,072`) at `v = 25` on `(3, 9)`, `(3, 10)` and `(4, 8)`; `Heis(3)` (`v = 27`, `8,192`) on `(4, 9)` and `(5, 8)` (together with the SAT results above, all 5 finite groups of order 27 are excluded for those two pairs); `Heis(3) + 1` (`16,384`) and `PSL(2, 7) / S_3` (`32`) at `v = 28` on `(3, 11)` and `(4, 10)`; `Heis(3) + 2` (`65,536`) and `PSL(2, 7) / S_3 + 1` (`64`) at `v = 29` on `(4, 11)`; `A_5 / Z_2` (`v = 30`, `2,048`) on `(5, 10)`; and `A_5 / Z_2 + 1` (`v = 31`, `4,096`) on `(6, 9)`. Validation on known bounds found real non-metacyclic Cayley witnesses (`F_21` gave 21 hits on `(4, 6)` and 42 on `(4, 7)`; `Heis(3)` gave 9 hits on `(2, 11)` and 9 on `(3, 11)`).
- **Exhaustive `2 x Z/19Z` (`19x2+0`) sweep for `(8, 11)` at `v = 38`.** This settles the ansatz that timed out at 180 s in the CaDiCaL table, the last unresolved 2-block circulant ansatz across the open cells. Quotienting losslessly by `Aut(Z/19Z)/{+-1} x S_2` (`14,602` canonical `(S_A, S_B)` pairs) and `Z/19Z` block-B shifts (`27,596` necklaces), together with a sound single-block necessary filter (`6,073` surviving pairs), reduced all `2^37 = 137,438,953,472` graphs to `167,590,508` canonical graphs (verified exact against unreduced brute force at `k = 5, 7` over 40 triples with 0 mismatches). Result: 0 hits, median `0.47 s` in Bend 2 and `5.26 s` in Lean 4 (3 repeats, 3 CPU threads). Validation on `(9, 10)` at `v = 38` (`7,467` surviving pairs, `206,059,332` canonical graphs) found 2 canonical hits in `0.45 s`.

## Upper bounds: where counting stops

The deficit budget `B_eff` is what's left of the codegree caps after Goodman's identity and parity. `B_eff = 0` forces strongly regular graphs, which spectral arguments exclude. At `p = 2(m + n) + 1` vertices that happens only for `g = n - m` in `{0, 1, 2, 3}`, or `g = 4` with `n` even.

- **Odd `n` at gap 4, `(7, 11)` at `p = 37`:** The exact parametric histogram and clean-split classifier of `BookRamsey59.lean` reproduces `(5, 9)` (`129` parity-valid histograms, `10` relaxed survivors across 6 histograms) and gives `272` histograms and `32` survivors across 11 histograms (all supported on degrees `{16, 17, 18}`) for `(7, 11)`. Beyond new or widened branches (`[4, 32, 1]`, `[0, 30, 7]`, `[1, 30, 6]`, `[3, 34, 0]` with `|T| = 4`, `[5, 32, 0]`), the Case IV analogue (`[1, 36, 0]`, one clean vertex of degree `16` whose neighborhood induces a `6`-regular graph `H` on `16` vertices with `2`-regular deficit `E` and alternating vector `v`) hits a genuine obstruction. For general `(m, m + 4)` at `p = 4m + 9`, the induced relation is `H^2 v + 3 H v - (m + 3) v = 0`, with discriminant `4m + 21` and `(d_H + r_1)(d_H + r_2) = m^2 - 6m + 1`. At `m = 5`, `4m + 21 = 41` is nonsquare and `m^2 - 6m + 1 = -4 < 0`, so `H + 4I >= 0` kills one root and irrationality kills the other; at `m = 7`, `k^2 + 3k - 10 = (k + 5)(k - 2)` has square discriminant `49`, both roots `-5` and `2` are integers inside `[-6, 6]`, and `(d_H + r_1)(d_H + r_2) = +8 > 0`, so neither `H + 6I >= 0` nor eigenvalue irrationality rules out Case IV.
- **Gap 6 with even `n`, `(4, 10)` at `p = 29`:** Parity cuts `B_raw = 87` to `B_eff = 28`, but both `m - 1 = 3` and `n - 1 = 9` are odd, forcing every `d = 13` vertex dirty (`min_row_def = 2`). The classifier leaves `474` histograms and `205` survivors across 70 histograms, of which 69 survive with zero clean vertices, leaving no clean core for clean-commutator arguments.
- **Gap 5 and beyond, and `(4, 7)` at `p = 22`:** Gap 5 has `B_eff / p = 2.0` (`455` to `866+` histogram survivors, no guaranteed clean vertices) and gaps 6 to 8 plus `(4, 7)` at `p = 22` have `B_eff / p >= 2.88` (`6.0` for `(4, 7)`). Lowering those upper bounds will likely require flag algebras/SDP or SAT.

- **Pitfall:** the walks through triangles that settle `(3, 15)` allow repeated vertex labels. Assuming that they're distinct would miss the short cycles.
