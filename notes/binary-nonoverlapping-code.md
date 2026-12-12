# Binary non-overlapping codes

## Constructions

Levenshtein's codes W_k(n) (1970), reversed, are the construction S_k(n) of Chee, Kiah, Purkayastha and Wang (arXiv:1209.0236, Section III): the words 0^k 1 w 1, where w has length n - k - 2 and no k consecutive zeros. The size is the number of such w, a k-step Fibonacci number. The best k is 3 for 10 ≤ n ≤ 19 and 4 for 20 ≤ n ≤ 35. The certificates here for n ≥ 23 are generators that print the code by a depth-first search over w. Checking such a code takes about 10 seconds at n = 30 (7.5 million words) and about 3 minutes and 3.5 GB of memory at n = 34 (104 million words).

Stanovnik, Moškon and Mraz (arXiv:2307.12593) build codes from solutions of an integer program (SQN, Proposition 10): L_1 = {0}, R_1 = {1}, and for i ≥ 2 the concatenations U_i of the words of L_j and R_{i-j}, for j from 1 to i - 1, are split into x_i words for L_i and the rest for R_i. The code is the union of the L_i R_{n-i}. Their optimal solutions are in their repository (github.com/magdevska/nono-codes, results/optimal_solutions.pdf). For 18 ≤ n ≤ 22, where these codes beat Levenshtein's, an optimal solution puts every word of U_i in L_i for i ≥ 6. The code is then the words 0 b_1 ... b_m with blocks 1, 01, 001 and 00011 and no block ending at position 2, 3 or 5, which is how the generators here print them. The same language at n = 23 has 75921 words, fewer than Levenshtein's 76424.

## Exhaustive search

For n ≤ 9, a maximum clique search finds the largest codes in seconds. It uses NetworkX's `max_weight_clique` on the graph whose vertices are the words that don't overlap themselves (148 at n = 9), with an edge between two words that overlap neither way. At n = 9 it finds 14 words, one more than Levenshtein's codes. Chee et al. searched this way up to n = 16.

The integer program settled n ≤ 29. Govindest reports an exact search for n = 30 to 34 based on it, with two independent implementations ([Zenodo archive](https://doi.org/10.5281/zenodo.24841553) and [release v1.3.0](https://github.com/Govindest/nonoverlap-30/releases/tag/v1.3.0)), which isn't certified here yet.

A useful pruning bound for the split program starts with the left and right count polynomials L and R through degree m. Let A be their product restricted to degrees above m. Compute W with constant 1 and positive-degree coefficients given by the coefficientwise maximum of LW and RW + AW². Then [x^n] AW bounds every completion. Indeed the unknown tails U and V satisfy U + V = A + LV + RU + UV through n, including the code in the last level. Multiplying by W and subtracting (W − 1)(U + V) gives U + V ≤ AW + WU(V − AW), so induction on degree gives U + V ≤ AW. Reversing L and R gives a second bound. These tests can prune a whole interval of splits by using the largest possible count on each side. This search at length 35 found the profile with one left word at lengths 1, 2, 3, 4 and 7 and none elsewhere.
