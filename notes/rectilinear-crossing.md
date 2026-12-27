# Rectilinear crossing number

## Point sets

- The point set files of Aichholzer's page (`aichholzer-crossing-page`), which has refused connections at times, are archived at `http://web.archive.org/web/2022id_/http://www.ist.tugraz.at/staff/aichholzer/research/rp/triangulations/crossing/data/best0NN.asc`. Note `staff/`: the same path without it isn't archived.
- Those sets aren't the best published: `chappell-2026-rcn-records` and `xia-2026-bounds` have better ones for most n. Some of Chappell's are in Eisenstein-lattice coordinates (X, Y) for the point (X/2, Y sqrt(3)/2), a linear image, so the integer pairs as given have the same crossings.

## Searches that fell short

- **Simulated annealing from scratch**, moving one point at a time: fell short within 5 to 15 minutes per run (best of 3 to 6 seeds) for n = 24 by 1, n = 26 by 1 (5251), n = 28 by 3 against the best known 7234, and n = 30 by 8. Occasionally jumping a point next to another random point didn't help for n = 24. Restricting to 3-fold rotational symmetry reached the optimum for n = 24, 27 and 30.
- Warm starts didn't help: starting from the n = 23 set plus a point for n = 24, or from the n = 27 and 29 sets minus a point for n = 26 and 28 (5263 and 7250 before annealing), ended no better than fresh runs.
- Warm starts across n from the page's sets didn't help either: removing one point from the (n+1)-point set (the best choice of point, for 30 <= n <= 99, skipping the few sets with coordinates of 2^30 or more) leaves 6 to 160 crossings more than the n-point set, and adding one point to the 99-point set (the best of many random places near its points) leaves 97 more than the 100-point set.
- Symmetric searches for `n = 28` (1 fixed at origin + 9 3-fold orbits, 4 seeds x 90 s) reached 7260 (against 7234), and for `n = 26` reached 6475 (5-fold + origin) and 7514 (2-fold), against 5250.
  - Accepting some moves that add crossings (with probability exp(-d/T) for d more crossings, T fixed) wasn't clearly better in a small trial with the faster program, 120 seconds, one run each: for n = 100 from 1463424 it reached 1463415 with T = 0, 1463411 with T = 0.3 and 1463415 with T = 1. For n = 75 none of the three moved from 450492, with more than half of the moves accepted, which suggests a wide plateau of equal counts.
- **Plateaus:** searches from the best sets stall for good at some n. Local search in several versions (one core each, up to about 40 CPU-hours in all) never improved the page's sets for 31 <= n <= 39 or 41 <= n <= 43, nor n = 45, 47, 51, 53, 63, 67, 69, 75 and 82 from the page's sets. A line sweep found nothing in 7 hours for n = 42, 62, 71 and 75, nor in 6 hours for n = 47, 53, 57 and 59.
- **GPU search** (`DROP`, `SPLIT` and `RELOCATE` seeds from neighboring n, about 2 GPU-hours): dedicated 120k-step deep runs with 3-arm rotational cloning and wide-beam `DROP`/`SPLIT` did not further move n = 67, 75, 77, 81, 85, 87, 89, 91, 93 and 95.
- Simulated annealing (T = 0.6 -> 0.05) was less productive per second than T = 0 plateau search for n from 60 to 100. Projective remappings that cut across the hull start too high in crossings to catch up; those with the line outside the hull work.

## Lower bounds

The crossing number of `K_n` with curved edges, Hill's `Z(n)` (formalized by OpenAI), is weaker than the known rectilinear bounds for every n >= 10: 60 against 62 for n = 10, and 9555 against 9726 for n = 30. Averaging from Klein's theorem is weaker still, reaching only 7 for n = 7.
