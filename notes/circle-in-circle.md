# Packing unit circles in a circle

## Status

- Upper bounds for every n = 1 to 36 are certified from Packomania's coordinates (`http://www.packomania.com/cci/txt/cci{n}.txt`, retrieved 2026-12-03, 12 decimal places, for circles of radius r(n) in a unit circle; scale by 1/r(n)).
  - Exact witnesses for n = 1, 2, 3, 4, 6, 7, 18 and 19. Each coordinate was recognized as a + b√m with small rational a, b (m = 2 or 3), then checked exactly at the known optimal radius. Packomania's packings of 18 and 19 both have radius 1 + √2 + √6, with coordinates in Q(√3).
  - n = 13 (R = 2 + √5, proved optimal by Fodor) has an outer ring of 10 centers at distance 1 + √5 from the origin in 5-fold symmetry, so its coordinates involve sin 36° = √(10 − 2√5)/4, which isn't a sum of rational multiples of square roots. So its certificate is a rounded decimal. An exact witness would need a witness format with nested radicals (a checker change, in its own pull request).
  - The other n use decimals: the packing is scaled up by 1 + 10^-8, centers are rounded to 9 places and the radius is rounded up to 8 places, about 4 × 10^-8 above the record.
- Lower bounds R(1) ≥ 1, R(2) ≥ 2 and R(3) ≥ 1 + 2√3/3 are proved in Lean (`CircleInCircleBasic.lean`). For n centers within ρ = R − 1 of the origin, ∑_{i<j} |cᵢ − cⱼ|² = n ∑ |cᵢ|² − |∑ cᵢ|² ≤ n²ρ², and it's at least 2n(n − 1), so ρ² ≥ 2(n − 1)/n. That's optimal only for n ≤ 3. It's also a valid but weak lower bound for every n, so it isn't certified beyond 3.
- Lower bounds for n = 22 to 36 (4.9 to 6.3, one decimal) come from Oler's inequality, n ≤ π(R − 1)²/(2√3) + π(R − 1)/2 + 1, as Lean proofs attested by Palomar (PALOMAR-2026-12-05-000031). Exact Oler thresholds are about 0.1 higher; for n = 22 and 23, R(20) ≥ 5.122 (literature) is stronger by monotonicity.

## Ideas

- R(4) = 1 + √2: four centers within ρ of the origin, pairwise at least 2 apart, have two at an angle of at most 90° from the origin, so ρ ≥ √2. Needs an angular-sorting argument in Lean.
- R(5) to R(7): the classical proofs (Graham 1968, Pirl 1969) also use the angles around the center, plus a case where one circle is at the center. R(6) = R(7) = 3 is the natural target: R(7) ≥ 3 would follow from R(6) ≥ 3 by monotonicity.
- The upper-bound records below 36 haven't changed since about 1998 (see the literature), so new witnesses there are unlikely. The activity is in lower bounds, through computer-assisted proofs (see `literature/coverage.yml`).
