# Hadamard maximal determinant

## Reading published matrices

- **Orrick and Solomon's database** (`orrick-maxdet`): the live site at indiana.edu is gone, and `web.archive.org/web/2019id_/http://www.indiana.edu/~maxdet/d{n}.html` works. Some pages give the matrix only as circulant or bicirculant blocks with a border, without the border signs. Trying each choice of the few free corner signs, and keeping the one whose determinant matches, works for every such page up to order 119.
- **Rokicki's circulant-pair page** (`rokicki-2005`): sizes there are of 0/1 matrices, so the ±1 order is one more.
- **Seberry's D-optimal design pages** (`seberry-d-optimal-designs`): check that the Gram matrix is `diag((n-2)I + 2J, (n-2)I + 2J)`. In orders 74 and 98 the first pair listed fails it, but later pairs pass.
- **Butbaia et al.** (arXiv:2608.22518): the versions differ (order 115 improved in v3, order 103 added in v3), so read the latest.

## Pitfalls

- Orrick's pages write determinants as `d × 2^(n-1)` and the factored `c × b^e × 2^(n-1)` with `b = (n-1)/4` or so; certificates need the full integer.
- Orrick and Solomon (2003), Table 1, gives `μ` with determinant `μ × k^(2k-1) × 2^n` for order `n + 1 = 4k + 1`, not `2^(n-1)`.
- Order 89's record (Farmakis and Kounias) has no published matrix. Their construction adds a row and column to a Hadamard matrix of order 88 of excess 792, which their paper says is 'available on request' rather than printing it; Orrick and Solomon's 3-normalized construction (Theorem 3.1) gives a matrix instead: a 3-normalized Hadamard matrix of order 88 of excess 744, from a negacyclic Goethals–Seidel array of four length-22 sequences with vanishing non-periodic autocorrelation, gives μ = 230 (PR 541).
- Orrick's page for order 11 says Ehlich proved the maximum, citing Galil and Kiefer (1980) as the first publication. Ehlich's 1964 paper on n ≡ 3 mod 4 only gives his general bound there (about 346783, against the maximum 327680), so the order-11 upper bound is credited to Galil and Kiefer, whose Section 2.3 describes Ehlich's unpublished proof.
- Order 50's first maximal matrix is Yang's (1966), with both blocks equal to Raghavarao's matrix of order 25. Raghavarao's 1959 paper itself stops at order 25.

Upper bounds need Lean proofs. Mathlib has Hadamard matrices but not Hadamard's inequality.
