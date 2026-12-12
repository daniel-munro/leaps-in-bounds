# Erdős minimum overlap problem

Upper bounds are certified by step functions (`format: steps`); lower bounds need a Lean proof of the continuous statement in `formal/LeapsInBounds/Statements/MinimumOverlap.lean`.

## Step functions

- **Published data.** Most constructions are uniform step functions on `[0, 2]` (or `[-1, 1]`, which is the same up to translation) and can be used as witnesses directly. Floating-point data (AlphaEvolve, TTT-Discover, Together AI, SimpleTES, EinsteinArena) sums to `N/2` only up to a rounding error of about 10^-14; adding the difference to the step farthest from 0 and 1 changes the overlap by far less than the precision of the published values. EinsteinArena's verifier instead rescales all the heights in floating point, so its scores aren't exact values. The 2026 self-archived constructions (Budala, Hallllllll, Kirschenman, Corollary Labs, QUANTÆGIS and others) give integer heights over a common denominator, and their exact values match the overlap computed here.
- **Exact replays (2026-12-11).** Haugland 2016 (51 steps, as printed): 0.380926853433086964...; AlphaEvolve (95): 0.3809230351084502; TTT-Discover (600): 0.3808753232177187; Together AI (600): 0.3808703105862199; SimpleTES (2400): 0.3808676758273267; Budala's 2048-step EinsteinArena profile: 0.38085658829748237, 4.8 × 10^-15 above the paper's U, which uses another profile; Corollary Labs (6848): exactly their fraction.
- **Size.** Many 2026 records use hundreds of thousands to millions of steps, beyond the 500 kB limit even compressed. A generator, or a refinement to a coarser grid as in QUANTÆGIS's 6848 steps, would be needed.

## Lower bounds

- The 2026 Lean proofs (Umaru, 0.380580; Samar, 0.38063623; Kirschenman, 0.3800) prove the discrete statement `M(N)/N ≥ c` for every `N`. Turning that into the continuous statement here needs the approximation of an admissible `h` by sets of integers (the easy direction of Swinnerton-Dyer's theorem), which isn't formalized here yet.
