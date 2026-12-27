# Snake-in-the-box and coil-in-the-box

Covers both `snake-in-the-box` and `coil-in-the-box`.

## Searches

- Plain depth-first search, with transitions limited to at most one new coordinate beyond those used so far and the next vertex chosen to have the fewest free neighbors, finds optimal snakes and coils for n <= 6 in seconds. For n = 7 it found nothing of length 50 (snake) or 48 (coil) within about 5 minutes, so larger n needs the published constructions.
- Records for n = 10 to 13 have moved every few weeks since mid-2025. The methods behind them are extending and rerouting existing records, priming searches with snakes from lower dimensions (`ace-2026a`), and "snakepit surgery" (`orland-et-al-2026`). Any new search should start from the current records, not from scratch.

## Upper bounds

- **The linear program over shell sizes is exhausted.** The shell cuts (`HypercubeShell`, `HypercubeF1Cuts`, `HypercubeStarCut`, `ShellLPBounds`, formalizing `hashimoto-2026-snake-coil`) give a linear program in the number of vertices, the shell sizes and F5. Its integer optima are attained by integer points that satisfy every cut (checked for n = 7 to 15), so further gains need new cuts, not a better LP over these ones. Its optimum before rounding is 7968.0 for coils and 7969.9 for snakes at n = 14.
- **Recording the edges between shells goes further** (`HypercubeEdgeShell`, `CoilEdgeLP`, `SnakeEdgeLP`): 7906 for coils at n = 14. For snakes the vertices next to an endpoint escape the parity and corner facts, which costs 1.2 to 1.9 in the bound on the number of vertices, and at n = 9 it gives 242, worse than 240.
- **What slack remains.** The main part is r(x) = 0 on Y_{n-3}: with r >= 1 there on average the coil LP would drop to about 7825 at n = 14 (floating point), but single vertices with r = 0 do occur locally. Not tried: finer types for Y_{n-3}, and the Y_{n-2} vertices with r = 1, whose two outside neighbours lie in shells {n-3, n-3} or {n-4, n-2} (`byrnes-harley-spinu-2026`, Appendix A, proof of Lemma 1). Adding this to the edge LP would give c(15) <= 15844 (floating point, not formalized).
