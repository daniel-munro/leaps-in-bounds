# Map folding

## Counting by listing every folding

- For the plain generators (one cell inserted at a time) the generator is the limit once the checker reads generator output as a stream: the Python search finds about 100,000 foldings a second on one core. 4 × 6 failed verification when run alongside another check, because its generator didn't finish within the checker's hour, so verify it alone. Generators that list only the foldings with cell 0 at the bottom and print every cyclic turn of each aren't held back by this: generating and checking run at about a million foldings a second on 8 cores, and memory is the limit: counting the distinct stacks keeps 8 bytes for each and about three times that while merging. The next sizes, 2 × 13 (1,429,703,548), 4 × 7 (1,483,144,208) and 3 × 9 (1,944,012,744), would take about half an hour at that rate but over 30 GB (estimated, not run).
- 2 × 10 prints 197 MB, just under the 200 MB limit on output that isn't read as a stream.
- Past 2 × 12 the exact counts need a count of distinct stacks that takes less memory, not a faster generator. If a witness listed only the foldings with cell 0 at the bottom and the checker multiplied their number by `mn` (sound, since turning a stack cyclically doesn't change which creases cross), 2 × 13, 4 × 7 and 3 × 9 would be 53 to 72 million stacks each.
- Reversing the stack and the symmetries of the map (flips, and the transpose of a square map) also take foldings to foldings, but some foldings are fixed by a combination of them and turns (the 5 × 5 count isn't divisible by 400), so using them needs a canonical form. Not tried, as the generator isn't the limit any more. Before the turns, keeping the partial stack as bytes of cell numbers instead of a string of digits gave the same output only 16% faster.

## Pitfalls

- In the counts by two noncrossing matchings along the rows (`MapFoldingCatalan.lean`), the two words can still describe paths of the wrong lengths or leave disconnected cycles, so they only bound the count from above.
- When closed intervals are removed from the two matchings (`Proofs/RootedGaps/`), keep both matchings on the original levels. In a $1\times3$ identity stack the two compressed words both read `UD`, but one arc joins levels 0 and 1 and the other joins 1 and 2. Identifying their compressed indices would discard this folding.
- A table on Code Golf Stack Exchange (question 276709) has 4 × 5 to 4 × 8, 4 × 10, 5 × 6 to 5 × 8 and 6 × 7, but its 4 × 9 entry conflicts with its 9 × 4 entry.

## Not in Lean

- The product construction gives at least `2 s(m) s(n)` foldings of an m × n map from foldings of strips, and would give much better lower bounds from the stamp counts, but this isn't proved in Lean.
- Upper bounds from the counting procedures weren't tried for larger maps, such as 2 × 9.
