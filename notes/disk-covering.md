# Covering a disk with disks

## Limits of the witness formats

- `points` refines squares in exact rational arithmetic until each lies in a disk. Optimal coverings are tight (three disk boundaries, or two and the unit circle, meet at a point), so it can only certify a radius rounded up.
- `voronoi` checks tight coverings exactly, but only for centers and radius that are sums of rational multiples of square roots. Nested radicals and roots of polynomials would need more general exact arithmetic. It also takes decimals: a covering known only to double precision passes with its centers rounded to 16 decimals and its radius rounded up in the 11th.

## Numerical search

Random starts alone can miss the optimum. For n = 10, 44 of them ended at 0.40144 or worse, against 0.39493 for a ring of nine around a center, which all 4 starts from rings of 1 and 9 reached. For n = 24, the first 300 starts stopped at 0.2453453, and only 4 of 1200 reached 0.2453017 (3 of them from rings of 1, 8 and 15). Moving each center to the middle of its points only gets near a local optimum: linear programs on the linearized distances are needed to converge to about 10^-13.

## Ideas

- The hexagon bound pi <= n (3 sqrt(3)/2) r^2 holds for n >= 26 (G. Fejes Tóth 1987, for translates), and Bambah and Rogers (1952) give pi <= (n - 1)(3 sqrt(3)/2) r^2 + pi r^2 for every n, which would improve the area bound for n = 21 to 25 (r(21) >= 0.2387). Neither source was read.
- New upper bounds for larger n, where the coverings aren't known to be optimal, would have to improve on the best known radius by more than the rounding.

## Sources and pitfalls

- Friedman's page gives only 3 digits for several upper bounds for n = 11 to 24 (≈0.347 and so on), so a rounded-up certificate of the same covering would not improve on the sources with precise values (VonEquinox for n = 11 to 20, Liyang1145/DiskCoveringProofs radius index for n = 21 to 24, exact 1/(√6+√3) for 25). Liyang1145's `assets/configurations/coordinates.csv` has approximate centers only for n = 11, 12, 14, 22 and 25. Friedman's page had n ≤ 12 from 2006 to 2018-02 and n = 13 to 25 (Tan 2018) by 2019-10.
- Barría's 2026 Preprints.org paper is blocked to automated fetches (read from a manual download): its LP/IP lower bounds improve only n = 21, and its coverings are about 3% off the best for n ≥ 22, so its method isn't a route to new upper bounds.
