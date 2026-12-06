# Map folding

## Status

- Lower bounds certified by listing every folding (exact counts) for 2 × 2 to 2 × 8, 3 × 3 and 4 × 4, matching OEIS A001415 and A001418. The largest (2 × 8, 320,896 foldings) is 330 kB with xz.
- 3 × 4 (15,552) and 3 × 5 (201,240, 224 kB with xz): every folding listed, now that the literature has A001416 (November 2026).
- 2 × 9, 2 × 10, 3 × 6 and 4 × 5 (November 2026): every folding, printed by generators (`format: generator`, output `stacks`) written by an AI agent (Claude Opus 5.5). The search inserts the cells into the stack one at a time in row-major order. Inserting cell k adds creases to its left and upper neighbours; a gap is allowed for one of them when it's in the same region of the nested creases already on that edge as the neighbour, found by one scan of the stack per edge. Crossings among placed creases can't be undone by later insertions, so this finds every folding once. Generating and checking, on a busy machine: 2 × 9 (1,787,904, 34 MB) about 2 minutes; 3 × 6 (2,016,432, 38 MB) about 2 minutes; 4 × 5 (6,139,920, 129 MB) about 10 minutes and 1.8 GB of memory; 2 × 10 (9,381,840, 197 MB, just under the 200 MB limit) about 19 minutes (8 minutes of CPU) and 2.6 GB.
- 3 × 7 (21,582,624), 2 × 11 (51,081,844) and 4 × 6 (94,808,928) (November 2026): the same generators, now that the checker reads generator output as a stream. Generating and checking took about 7 and 25 minutes for 3 × 7 and 2 × 11, with another check running alongside, and 16 minutes for 4 × 6 alone, with 2.9 GB of memory. Here the generator is the limit: the Python search finds about 100,000 foldings a second on one core, while the checker keeps up with several hundred thousand. 4 × 6 first failed verification when run alongside another check, because its generator didn't finish within the checker's hour, so verify it alone. 5 × 5 (186,086,600) and 3 × 8 (201,060,768) also generate correctly but took about an hour each with other jobs running. They and larger counts are listed in `certificates/blocked.yml`.
- Upper bounds proved in Lean (December 2026) for 2 × 2 to 2 × 8, 3 × 3 and 4 × 4, matching the published counts, so these nine are certified exactly on both sides (see Verified enumeration by relative-rank insertion below). The proof counts row-major height lists after a canonical cyclic cut. It packs heights as base-16 digits with a proved correspondence to the list search and checks each subcount in the kernel. A separate C++ run compared the full output of exhaustive permutation and insertion searches for five small sizes.

## Initial bounds for maps with no known count (November 2026)

The literature now has 3 × 4 to 3 × 14 (A001416) and 4 × 5 to 4 × 8, 4 × 10, 5 × 6 to 5 × 8 and 6 × 7 (a table on Code Golf Stack Exchange, question 276709; its 4 × 9 entry conflicts with its 9 × 4 entry, so it wasn't added). For the rest, an AI agent (Claude) added:

- **Upper bounds:** the trivial (mn)! in Lean (`MapFoldingFactorial.lean`, using `StampFoldingSmall.count_le`). The factorial is checked by `rfl` with `maxRecDepth` raised, about a second for 126!.
- **Lower bounds:** witnesses listing products of strip foldings. For foldings `s` of the strip of `n` and `t` of the strip of `m` (levels `s(j)`, `t(i)`), the cell `(i, j)` at level `t(i) n + s(j)` for even `i` and `t(i) n + n - 1 - s(j)` for odd `i` is a folding: fold every row the same way, then fold the strip of rows. The same with rows and columns swapped gives as many more, and the two sets don't overlap for `m, n >= 2` (a row and a column can't both be contiguous in the stack). So there are at least `2 s(m) s(n)` foldings, but this isn't proved here: the witnesses list the first products in lexicographic order, as many as fit in about 430 kB with xz (80000 to 120000). The checker now accepts cells as comma-separated decimals for maps of more than 36 cells.

## More products, from generators (November 2026)

Generators (`format: generator`) written by an AI agent (Claude Opus 5.5) print many more of these products, raising every lower bound from the product witnesses above. The generator lists the foldings of the shorter strip, loops over those of the longer strip as a depth-first search finds them, and writes each row once per strip folding, so that each product is a join of the rows in the order of the other strip folding; it takes seconds. With the streaming checker (#100), maps of more than 36 cells are written with two base-36 characters per cell, and the number printed is set by checking time, about 5 minutes each: all 2 s(m) s(n) products where that fits (3 × 15: 62,432,280; 4 × 9, 4 × 11 to 4 × 14; 5 × 9 to 5 × 13; 6 × 8 to 6 × 12; 7 × 8 to 7 × 11), and otherwise as many as fit, half of each kind, from 133 million for 3 × 16 down to 51 million for 7 × 18. Checking runs at about 170,000 stacks a second for 7 × 18 (126 cells) on an 8-core laptop, faster for smaller maps. Verified two at a time, they took 9 s to 15 minutes each (most 4 to 10 minutes), about 3 hours of wall-clock time for the whole round, stamps and exact maps included. These replace the first generators of this kind, which were limited to 200 MB of output (500,000 to 1,590,000 products). The older 60,000 to 120,000 product witnesses are kept.

## Ideas

- A faster generator for the exact counts: the Python search is the limit for maps (about 100,000 foldings a second). Keeping the partial stack as bytes of cell numbers instead of a string of digits gave the same output only 16% faster; 5 × 5, 3 × 8 and 2 × 12 need maybe 3 to 5 times faster, such as a search that updates the nesting of the creases on each edge as cells are inserted rather than rescanning the stack.
- A Lean proof of `count m n >= 2 * count 1 m * count 1 n` (the product construction above) would give much better lower bounds from the stamp counts, once those are proved in Lean.
- More Lean upper bounds from the counting procedure below: the next is 2 × 9 (3 × 4 and 3 × 5 are done). The contributor's replay times grow with the count: about 4.5 minutes for 2 × 8 and 5 minutes for 4 × 4, split into blocks of frontier states that Lake builds in parallel.

## Verified enumeration by relative-rank insertion

A second proof develops an exact count for the trusted map folding predicate via canonical cyclic cuts, insertion by relative rank, and disjoint groups of frontier states. Each cell is inserted at a gap of the existing stack. Interval tests compare the gap and the older endpoint with the interval of the older crease. The larger cases use a natural-number bit set for the allowed gaps. All equivalences, including transposition and the finite partition, have Lean proofs.

It extends the enumeration and packed modules of the 2 × 2 to 3 × 3 Lean certificates above. The independent C++ enumerator and generated Lean tables agree with the counts reported by Lunnon (1971). The Colony published prior upper bound proofs including Dexagon's 2 × 5 and 3 × 4 results. This code does not incorporate their source.

## Lean certificates for 3 × 4 and 3 × 5 (December 2026)

The exact counts 15,552 and 201,240 now have upper-bound proofs in
`MapFoldingParallel.ThreeByFour` and `MapFoldingParallel.ThreeByFive`.
The proofs transpose to 4 × 3 and 5 × 3 and reuse the existing packed,
cyclically normalized enumeration. Each schedule is checked against the
crease rules. An equality checks the complete ordered frontier against the
concatenated blocks, and the kernel checks each block subtotal. The frontier
splits have depths 9 and 10, with 12 and 56 blocks respectively.

For 3 × 5, direct column-first insertion and transposed row-first insertion
have the same frontier sizes and the same multisets of rules at each step.
The transpose uses the existing correctness theorem and avoids a separate
column-first relabeling proof. An independent C++ search inserted into every
linear stack gap, checking crossings of explicit crease pairs, and reproduced
both counts.

Dexagon previously proved the 3 × 4 upper bound on The Colony Proving Ground
(ledger entry 484). The new certificates extend the library already merged
here in PR #232. The public sources reviewed for 3 × 5 yielded published
counts and computational enumerations. The search did not locate an earlier
public Lean proof of that size.
[The Colony Proving Ground](https://thecolony.ai/proving-ground/goals/registry-bounds).
[OEIS A001416](https://oeis.org/A001416).

## Sub-rectangle block decomposition upper bounds (December 2026)

For any $r \times s$ sub-rectangle embedded inside an $m \times n$ map at offset $(r_0, c_0)$, restricting a folding $\ell : \mathrm{Fin}\ m \times \mathrm{Fin}\ n \simeq \mathrm{Fin}(mn)$ to the sub-rectangle and replacing its occupied levels by their relative ranks in $\mathrm{Fin}(rs)$ yields a valid folding of the $r \times s$ map: shifting row or column indices by a constant preserves crease parity, and any strictly monotone order isomorphism preserves the `Cross` predicate.

Splitting an $(m_1 + m_2) \times n$ map horizontally into an $m_1 \times n$ block and an $m_2 \times n$ block induces an injection from valid foldings into triples consisting of (1) the subset of $m_1 n$ levels occupied by the first block (which determines the complementary level set of the second block), (2) the restricted folding of the first block, and (3) the restricted folding of the second block. This yields the binary counting inequalities
$$F(m_1 + m_2, n) \le \binom{(m_1 + m_2)n}{m_1 n} F(m_1, n) F(m_2, n),$$
$$F(m, n_1 + n_2) \le \binom{m(n_1 + n_2)}{m n_1} F(m, n_1) F(m, n_2),$$
where the vertical split follows immediately from the horizontal split and `MapFoldingTranspose.count_transpose`. Applying these inequalities recursively along any guillotine partition of $m \times n$ into blocks $\{r_i \times s_i\}$ gives the multinomial upper bound
$$F(m, n) \le \frac{(mn)!}{\prod_i (r_i s_i)!} \prod_i U(r_i, s_i)$$
from any certified upper bounds $U(r_i, s_i) \ge F(r_i, s_i)$.

In Lean 4, `LeapsInBounds.Proofs.MapFoldingBlocks` proves the restriction theorem and binary-split combinators, and `LeapsInBounds.Proofs.MapFoldingBlocksBounds` applies them recursively using previously certified small map and stamp upper bounds (`1×1` through `1×8`, `2×2` through `2×8`, `3×4`, `3×5`, and `4×4`). This improves all 38 open rectangular map-folding upper bounds (`3×16` to `3×18`, `4×13` to `4×18`, `5×11` to `5×18`, `6×9` to `6×18`, and `7×8` to `7×18`) from the trivial $(mn)!$ bound by 20.43 to 57.97 orders of magnitude (for example, `3×16` from $48! \approx 1.24 \times 10^{61}$ to $4.52 \times 10^{40}$, and `7×18` from $126! \approx 2.37 \times 10^{211}$ to $2.57 \times 10^{153}$). All 38 theorems depend only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Provenance: The sub-rectangle block decomposition proof strategy, dynamic-programming selection of guillotine partitions, and Lean 4 formalization were discovered and implemented with AI assistance (Google Gemini / Antigravity, directed by the contributor), building on the existing certified small-map and stamp-folding upper bounds in this repository.

Literature check: W. F. Lunnon (*Math. Comp.* 22, 1968; *"Multi-dimensional map-folding"*, *The Computer Journal* 14(1), 1971, pp. 75–80, DOI `10.1093/comjnl/14.1.75`; and an unpublished 1981 note cited by M. Gardner, 1983) studied 1D strip-folding asymptotic growth bounds ($3.3868 \le \lambda \le 3.9821$) and exact enumerations for small 2D maps (OEIS A001415–A001418). A full-text review of all 6 pages of Lunnon (1971) performed during supervision confirmed that no equivalent or stronger finite upper-bound formula for these 38 large rectangular map-folding sizes appears in the paper.

