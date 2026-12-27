# Schur numbers

## Residue templates

Most lower bounds for larger `k` color `Mq + r` by a coloring of fewer colors for `r` in a set `R`, and give the other residues mod `M` new colors, each sum-free mod `M`. The template of the S(8) >= 5372 coloring is `M = 10`, `R = {-7, -6, -1, 0, 1}`, with new colors `{2, 5, 8}` and `{6, 7}` and the integers 1 and 2 patched by hand: `S(k + 2) >= 10 S(k) + 2`.

- With two new colors and all representatives `<= 0` the best is `M = 9`, `9 S(k) + 3`, so a positive representative, which leaves small integers to patch, is worth allowing.
- With three new colors, a backtracking search found `M = 33` with `min(R) = -26` (`S(k + 3) >= 33 S(k) + 6`, as in `rowley-2019`) to be the best for `M = 33`, and nothing for `M = 34` with representatives in `(-34, 0]`. From S(6) >= 538 it gives 17760, below the literature's 17803. The two-color template from S(7) gives less still.
- `m = 4` from S(5) = 160 would need `M >= 111`; 17803 = 111 * 160 + 43 suggests such a template. The plain backtracking search is too slow for `M` that large; a SAT encoding might work.

## Pitfalls

- Formalpedia's `schur_number_exact` (S(5) = 160) was retired as a defective statement.
- Rowley (arXiv:2011.11292) states WS(10) >= 70778. The v1-v3 value 70782 came from an S(9) value 1 too large.
