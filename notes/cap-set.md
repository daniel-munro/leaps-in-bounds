# Cap sets

- Plain depth-first search finds optimal caps for n <= 4 instantly. Caps for n = 5 and 6 come as hyperplane sections of the n = 7 cap: the largest section of the 236-cap has 112 points, and the largest section of that has 45. The largest section of the 45-cap has only 18 points, so the 20-cap for n = 4 came from search.
- FunSearch reports finding the 512-cap in only 4 of 140 runs, and X-evolve (arXiv:2508.07932) matches it but doesn't beat it. Any new search for n = 8 should start from the 512-cap, not from scratch.
- Not checked against an independent source: `versluis-2017` (a bachelor's thesis), `thackeray-2022` (a preprint), and `hashimoto-2026-cap-set`'s r(7) <= 286 and what follows from it, which rest on 128-bit integer Farkas certificates (`doi:10.5281/zenodo.24850402`). The one-step bounds of its Lean proofs stop at r(6) <= 114, r(7) <= 296 and r(8) <= 783.
