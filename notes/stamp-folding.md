# Stamp folding

- n = 19 (622,945,970 foldings) might fit in an hour, but the hashes would need about 15 GB of memory at the peak of a merge.
- Listing all permutations in the kernel gives upper bounds for n = 4 to 7 in about 10 seconds, but n = 8 (40320 permutations) didn't finish in 10 minutes. Crossing creases have to be pruned as heights are assigned.

## Ideas

- n = 19 by generator: the hashes would fit in less memory as a sorted file merged in pieces, or with the stacks printed in increasing order so that distinctness is a comparison with the previous one.
- Upper bounds for n = 10 and beyond: replace the list of all permutations with a pruned search that places stamps one at a time and abandons a branch as soon as two creases cross, as in `SchurSmallUpper.lean`. Prove it complete for the foldings, rather than for all permutations. The counts grow by about 3.5 per stamp, so even a pruned search has to visit every folding, which limits it to n of about 12 to 14.
- Lower bounds for n ≥ 14 as Lean proofs: the same verified count, proved to be exact. This means showing that every list it counts is a folding, which is the converse of `ok_levels`.
