# Zarankiewicz numbers

## Conventions

Guy's tables and OEIS A001197, A001198 and A006616 give k_t(n), the fewest 1s that force a t × t submatrix of 1s, which is z(n;t) + 1. OEIS A072567 and A350304 give z(n;2) and z(n;3) themselves, and A339635 gives n² − z(n;t). Collins et al. (2016), Tan (2022) and Davies use z directly.

For n ≤ 2t the values have closed forms, z(n;t) = n² − 2n + 2t − 1 for t + 1 ≤ n ≤ 2t − 1 and 4t² − 3t − 1 for n = 2t (Balbuena et al. 2007, Theorem 1.2, and Griggs and Ouyang 1997 for n = 2t), which the tables agree with. Collins et al.'s Table 7 breaks this at z(10;6) = 95, which should be 91.

## Simulated annealing

Flip one entry at a time, with energy −(number of 1s) + 1.5 × (number of t × t submatrices of 1s), at a temperature cycling between about 0.2 and 0.6. The change in the penalty from flipping (i, j) is the number of (t − 1) × (t − 1) submatrices of 1s in the rows that have a 1 in column j and the columns that have a 1 in row i, found with bitmasks. About 10^8 flips per run take seconds for n ≤ 20 and a few minutes for n = 40.

With 3 or 4 runs of 10^8 flips, it reached the published values of z(n;2) for all n ≤ 32, z(n;3) for n ≤ 15 and n = 17, z(n;4) for n ≤ 13 and z(n;5) for n ≤ 13 and n = 15. z(14;5) = 150 and z(16;5) = 192 took a run of up to 2 × 10^9 flips each. It fell short at z(16;3) = 128 (127 after six runs of 10^9 flips) and at z(n;3) for 18 ≤ n ≤ 24, by 1 at n = 18 and by 19 at n = 24, where the best matrices are cyclic or highly symmetric.

## Circulant matrices

A circulant matrix has each row the one above shifted one place, so it's given by the set S of columns of 1s in row 0, and it's K_{t,t}-free if no t − 1 other rows share t columns of 1s with row 0. A depth-first search over S containing 0, pruning on that test, is exhaustive in seconds for n ≤ 40 and t ≤ 5.

The largest circulants give the best known matrices for z(24;3) = 240 (Davies's), z(26;3) ≥ 260 and z(16;4) ≥ 160, and for z(n;3) at n = 27, 28 and 30 they beat simulated annealing by a wide margin (330 against 305 at n = 30). They are poor for t = 2, where |S| ≤ 6 for n ≤ 40, and for t = 5. Simulated annealing started from the best circulant added nothing to it for t = 3 and n = 27, 28 and 30.

## Roman, row-deletion and closed-form upper bounds

Three elementary pure-kernel upper bound arguments are formalized in `formal/LeapsInBounds/Proofs/ZarankiewiczUpper.lean` (no `native_decide`):

- **Roman (1975) rectangular convexity bound**: double-counting t-element row subsets against column degrees gives `∑ c, choose (deg c) t ≤ (t - 1) * choose m t` on K_{t,t}-free m × n matrices, and combining with the discrete tangent inequality `choose k (t - 1) * d ≤ choose d t + (t - 1) * choose (k + 1) t` yields `Z(m, n, t, t) ≤ ((t - 1) * choose m t + n * (t - 1) * choose (k + 1) t) / choose k (t - 1)` for any k ≥ t - 1. On square m = n matrices this is tight at projective-plane-like parameters for t = 2 and improves the previous analytical upper bounds on the n = 25, 26, 28, 29, t = 3 frontier.
- **Iterated row-deletion averaging**: deleting each row from an (m + 1) × n K_{t,t}-free matrix and summing over all m + 1 rows yields `Z(m + 1, n, t, t) ≤ ⌊(m + 1) * Z(m, n, t, t) / m⌋`. Starting from an m × n rectangular Roman base with m ≤ n − 1 strictly beats square Roman alone at many parameters, including t = 2 (n ∈ {10..12, 18..20, 28..30, 37..40}) and t = 3 (n = 27 from m = 24, n = 30 from m = 24).
- **Zero-counting pigeonhole bounds for n ≤ 2t**: partitioning rows by zero counts forces at least `2n - 2t + 1` zeros when `t ≤ n ≤ 2t - 1` (`z(n; t) ≤ n^2 - 2n + 2t - 1`) and at least `3t + 1` zeros when `n = 2t` (`z(2t; t) ≤ 4t^2 - 3t - 1`).

Limits of these methods: Roman convexity + row deletion uses only single-column degree convexity and ignores global finite-geometric obstructions and parity constraints. Consequently it remains loose where exact finite-geometry/polarity bounds or SAT/ILP refutations are known (such as intermediate t = 2 orders between q^2 + q + 1 values and small t ≥ 3 instances); closing those gaps requires formalizing projective/elliptic-curve/polarity degree refinements or importing LRAT/SAT refutations rather than tuning k or m.
