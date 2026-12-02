# Covering a disk with disks

## Status

- r(1) = 1 and r(2) ≤ 1 are proved in Lean (`DiskCoveringOne.lean`).
- r(2) ≥ 1, r(3) ≤ √3/2, r(4) ≤ √2/2 and r(7) ≤ 1/2 are proved in Lean (`DiskCoveringSmall.lean`). The upper bounds use the optimal coverings with explicit centers: each point of the unit disk is rotated into the sector nearest one center, where the covering inequality reduces to a polynomial one that `nlinarith` proves, using √3² = 3 for the rotations. The lower bounds r(3) ≥ √3/2, r(4) ≥ √2/2 and r(7) ≥ 1/2 need an argument about the arcs of the unit circle each disk covers, which isn't formalized yet.
- `scripts/generate_images.py` draws these coverings for n = 3, 4 and 7, checking the radius against the exact value and the coverage on a fine grid.
- The `points` witness format uses exact rational arithmetic, refining squares until each lies in a disk. Optimal coverings are tight (three disk boundaries, or two and the unit circle, meet at a point), so it can't certify an optimal radius itself, only one rounded up: for example 7 disks of radius 0.50001 in the hexagonal arrangement pass in well under a second, and 0.49999 fails.
- The `voronoi` format (December 2026) checks tight coverings exactly, for centers and radius written as sums of rational multiples of square roots. It tests every critical point of the distance to the nearest center: Voronoi vertices inside the disk, bisector intersections with the unit circle, and the boundary points opposite each center. It certifies the optimal coverings for n = 9 (√2−1, the 8-fold ring around a center) and n = 19 (√13/13, a patch of the triangular lattice), and Tan's covering for n = 25 (1/(√6+√3)). Records whose radii aren't of this form, or whose exact centers aren't published, are still blocked.
- New upper bounds for larger n (where the records aren't known to be optimal) could still be certified, if they improve by more than the rounding.

- r(n) >= 1/sqrt(n) for every n, by area, is proved in Lean (`DiskCoveringArea.lean`), with certificates for n = 21 to 25, which had no lower bound. It uses Mathlib's `EuclideanSpace.volume_closedBall_fin_two` and `measure_iUnion_fintype_le`.

## Ideas

- The hexagon bound pi <= n (3 sqrt(3)/2) r^2 holds for n >= 26 (G. Fejes Tóth 1987, for translates), and Bambah and Rogers (1952) give pi <= (n - 1)(3 sqrt(3)/2) r^2 + pi r^2 for every n, which would improve the area bound for n = 21 to 25 (r(21) >= 0.2387). Neither source was read here.

- Exact verification of tight coverings whose radii aren't sums of rational multiples of square roots (nested radicals, roots of polynomials) would need more general exact arithmetic than the `voronoi` format's.
- Several literature upper bounds for n = 11 to 24 come from Friedman's page, which gives only 3 digits (≈0.347 and so on). The current records now have precise values (VonEquinox for n = 11 to 20, Liyang1145/DiskCoveringProofs radius index for n = 21 to 24, exact 1/(√6+√3) for 25), so a rounded-up certificate of the same covering would not be an improvement. Liyang1145's `assets/configurations/coordinates.csv` has approximate centers only for n = 11, 12, 14, 22 and 25.
- Literature search, 2026-11-24: Bezdek 1983 (Beiträge Algebra Geom. 14) is free at GDZ Göttingen (PPN301416052_0014, LOG_0006). Nurmela 1999 (TUCS) and Melissen's 1997 thesis aren't online anywhere found (research.fi, Utrecht, Wayback of tcs.hut.fi). Barría's 2026 Preprints.org paper is blocked to automated fetches (read from a manual download): its LP/IP lower bounds improve only n = 21, and its coverings are about 3% off the best for n ≥ 22, so its method isn't a route to new upper bounds. Friedman's page was unchanged from 2006 to 2018-02 (n ≤ 12) and had n = 13 to 25 (Tan 2018) by 2019-10.
