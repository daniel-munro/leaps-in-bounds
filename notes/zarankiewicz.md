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

## Deleting and adding rows and columns

Deleting a row and a column, or adding them, moves a matrix to the next n, and the result can then be filled greedily. From the 28 × 28 circulant, deleting a row and a column that cross at a 1 gives 287 at n = 27, and no other pair gives more after filling. Adding to it a row and a column with 4 1s each, the most that create no 3 × 3 submatrix of 1s (found by exhaustive search), gives 316 at n = 29. Simulated annealing started there, at temperatures between 0.05 and 0.25, reached 318 in each of 4 runs of 2 × 10^8 flips, and started from 287 and 318 it added nothing. The 30 × 30 circulant does worse: deleting one row and column gives 309 at n = 29, and deleting three gives at most 272 at n = 27 in 3000 random choices.

## Other groups

Replacing the cyclic group by a group G of order n, with row x having its 1s in the columns xS, gives a matrix with no t × t submatrix of 1s if |S ∩ g_2 S ∩ ... ∩ g_t S| ≤ t − 1 for all distinct g_2, ..., g_t other than the identity. The same depth-first search over S for 69 groups of orders 14 to 18, 24 to 30 and 33 to 40 (direct and semidirect products of cyclic groups, dicyclic groups and the Heisenberg group of order 27, which miss some groups of orders 16, 18, 24, 36 and 40) gave more than the cyclic group only for z(25;3), 250 from Z_5 × Z_5 against 225, and z(16;5), 192 from Z_4 × Z_4 against 176. Every row of such a matrix has the same number of 1s.
