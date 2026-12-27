# Covering designs

## Pitfalls

- The repository's log enters its starting values as 'JCD article' (Gordon, Kuperberg and Patashnik 1995), dated 1996. Those are the paper's tables, which credit earlier constructions in turn.
- Gordon's errata page (dmgordon.org/errata) withdraws the paper's C(14,7,3) <= 14, which came from a bug in a program, and the optimality stars on its (11,7,6) covering of 84 blocks and (14,5,3) covering of 47. Radziszowski later showed C(14,7,3) = 15.
- Sidorenko's Turán survey (1995) uses T(n,k,r) = C(n,n-r,n-k), and some of its small claims are off (T(9,7,4) = 4 where C(9,5,2) = 5; T(12,8,4) <= 26 probably means T(12,7,4)). Mills (1979) and Todorov (1985) settle every C(n,k,t) <= 3(t+2)/2 by explicit conditions on n/k; checking those conditions by script against the repository found no disagreement.
- Applegate, Rains and Sloane's C(13,7,6) >= 257 isn't in the repository, which gives 251.
- The repository's lower bounds come with no sources, and some changed between the snapshot on GitHub (2022-12) and the Zenodo release of the frozen database (2026-11), which is the one to use.

## Limits of the counting arguments

For (10,5,3), (12,6,3) and (14,7,3), counting incidences at the candidate sizes 16, 14 and 14 forces every point to have the same degree. To test the limits of the local argument, represent each other point by the set of incident rows in a single point link. Fill columns in decreasing size, requiring pairwise intersection, column size at least three, distinct rows and row sum k − 1. Feasible single links survive in all three cases. A further test is to match the multiplicity of each triple across its three links.
- For pair coverings with v = r(k − 1) + 1, the cap on the number of tight points relies on each pair through such a point occurring exactly once. When r(k − 1) exceeds v − 1, that no longer follows from the degree alone.
- In matching two point links, a permutation used to normalize the first side must also act on the second. Reducing the two sides independently can discard distinct alignments.

## Ideas not yet tried

- Lower bounds above the Schönheim bound in Lean: an exhaustive search up to symmetry whose result is checked in Lean.
- Upper bounds below the repository's records: local search on blocks (simulated annealing or tabu, as the repository's contributors used), and coverings invariant under a cyclic or affine group, which the repository's 'hill-climb on cyclic orbits' and 'affine orbits' entries used.
