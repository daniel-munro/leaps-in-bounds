# Hadamard maximal determinant

## Where record matrices come from

- **Orrick and Solomon's database** (`orrick-maxdet`, archived; the live site at indiana.edu is gone). Each order page gives a matrix `R` (several, `R1`, `R2`, … for some orders) as rows of `+` and `-`, its determinant as `d × 2^(n-1)`, and the Gram matrix. Some pages give the matrix only as circulant or bicirculant blocks with a border (`X` corner entries, "row-pairs" whose rows are first rows of circulants). Building a full matrix from those needs the border signs: trying each choice of the few free corner signs, and keeping the one whose determinant matches, works for every such page up to order 119. The Wayback CDX API was unavailable; fetching `web.archive.org/web/2019id_/http://www.indiana.edu/~maxdet/d{n}.html` directly works.
- **Rokicki's circulant-pair page** (`rokicki-2005`). Sizes there are of 0/1 matrices, so the ±1 order is one more: a 0/1 matrix `M` of order `N` gives the ±1 matrix `[[1, 1ᵀ], [1, J - 2M]]` of order `N + 1`, with determinant `2^N det M` in absolute value. The strings in the table are split into two circulant first rows; the subpages `best{N}.html` give full 0/1 matrices, which are easier to use. This is the only source found for orders 105, 109 and 117.
- **Seberry's D-optimal design pages** (`seberry-d-optimal-designs`), for n ≡ 2 mod 4: supplementary difference sets `A`, `B`, as circulants, give `[[A, B], [-Bᵀ, Aᵀ]]`, whose Gram matrix must be `diag((n-2)I + 2J, (n-2)I + 2J)`. Check the Gram matrix: in orders 74 and 98 the first pair listed fails it, but later pairs pass.
- **Butbaia et al.** (`butbaia-2026a`, `-b`, `-c`, arXiv:2608.22518) give sequences for structured constructions in orders 51, 103, 107, 111, 115 and 119, found by reinforcement learning; order 51 uses a bordered three-block form `[[1, j, -j], [j, A, B], [j, -B, -Aᵀ]]`. The arXiv versions differ (order 115 improved in v3, order 103 added in v3), so read the latest.

## Upper bounds

The general bounds are simple to evaluate exactly: Barba's `√(2n-1)(n-1)^((n-1)/2)` for odd n, Ehlich and Wojtas's `(2n-2)(n-2)^((n-2)/2)` for n ≡ 2 mod 4. Ehlich's bound for n ≡ 3 mod 4 is `√G`, with `G = max_s (n-3)^(n-s) ∏ᵢ (n-3+4rᵢ) (1 - Σᵢ rᵢ/(n-3+4rᵢ))`, where the `s` block sizes `rᵢ` are as equal as possible and sum to n. The best `s` is 5 for n = 7 and 11, 6 for 15 to 59, and 7 from 63 to 119; this reproduces the ratios to the bound on Orrick's pages, and matches Ehlich's own paper (Satz 3.3, where order 11 has D(5) = D(6)). Every upper bound needs a Lean proof (see `certificates/blocked.yml`); Mathlib has Hadamard matrices but not Hadamard's inequality.

## Pitfalls

- Orrick's pages write determinants as `d × 2^(n-1)` and the factored `c × b^e × 2^(n-1)` with `b = (n-1)/4` or so; certificates need the full integer.
- Orrick and Solomon (2003), Table 1, gives `μ` with determinant `μ × k^(2k-1) × 2^n` for order `n + 1 = 4k + 1`, not `2^(n-1)`.
- Order 89's record (Farmakis and Kounias) has no published matrix. Their construction adds a row and column to a Hadamard matrix of order 88 of excess 792, which their paper says is 'available on request' rather than printing it; Orrick and Solomon's 3-normalized construction (Theorem 3.1) gives a matrix instead: a 3-normalized Hadamard matrix of order 88 of excess 744, from a negacyclic Goethals–Seidel array of four length-22 sequences with vanishing non-periodic autocorrelation, gives μ = 230 (PR 541).
- Orrick's page for order 11 says Ehlich proved the maximum, citing Galil and Kiefer (1980) as the first publication. Ehlich's 1964 paper on n ≡ 3 mod 4 only gives his general bound there (about 346783, against the maximum 327680), so the order-11 upper bound is credited to Galil and Kiefer, whose Section 2.3 describes Ehlich's unpublished proof.
- Order 50's first maximal matrix is Yang's (1966), with both blocks equal to Raghavarao's matrix of order 25. Raghavarao's 1959 paper itself stops at order 25.
