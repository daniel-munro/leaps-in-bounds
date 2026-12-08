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
