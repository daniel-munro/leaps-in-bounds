# Golomb rulers

## The polymatroid linear program is exhausted

Summing the distinct differences over a set of pairs of marks gives a linear inequality in the gaps for each set. The linear program with all of them gives lower bounds for every n (`formal/LeapsInBounds/Proofs/GolombDual/`), but falls short of the literature values at every n from 7 to 29: 542 against 585 at n = 28, for example.

Exact rational feasible gap vectors, checked against every subset inequality, bound the optimum from above (computed in Python, not in Lean):

- n = 28: at most 541.391530, so 542 is the ceiling.
- n = 29: at most 584.675524, so 585 is the ceiling.
- n = 30: at most 629.738772, so 630 is the ceiling. Adding the optimal lengths of all contiguous sub-rulers up to G(28) = 585 leaves the optimum below 630 as well.

So better bounds need something other than more sets of pairs.

## Pitfalls

- In the exhaustive search that rules out length 630 for n = 30, a Lean implementation that reduced the last case in one kernel computation caused the Lean process to exit 137 in the repository verifier. The search had to be partitioned into cells, and each cell's tree into leaves of about 1,500 instructions.

## Not tried

- **Stronger LP/MILP relaxations from the literature:** The stronger formulations of Hansen, Jaumard and Meyer and of Meyer and Jaumard (2006) -- using binary difference-indicator variables, conflict/clique cuts, modular/parity cuts, or non-contiguous subset bounds -- were not tested. (Contiguous `29`-mark sub-ruler constraints were also not added to the `n = 30` probe.)
- Integer linear programming (branch-and-cut) or SAT/CP encodings, to close the integrality gap between the LP ceiling and the true lengths.
- A search for short rulers, and the linear program beyond n = 30.
