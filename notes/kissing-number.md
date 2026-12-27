# Kissing numbers

A witness is a set of integer vectors of one squared norm (see the [certificates README](../certificates/README.md)), and the checker caps coordinates at 2^20 in absolute value.

## Rounding codes that have slack

A code whose largest cosine is clearly below 1/2 needs no exact coordinates: each point can be moved to a nearby integer point of the sphere of squared norm R^2. This worked for the 592 points in 11 dimensions and the 840 in 12 from Henry Cohn's table of spherical codes (https://spherical-codes.org).

Codes with too little slack can't be handled this way. Rounding moves a cosine by about 5 / R, which is about 5e-6 even with coordinates near the cap of 2^20.

- 11 dimensions, 593 points (`novikov-et-al-2025`): the table's code has largest cosine 0.4999997274, a slack of 2.7e-7: too coarse.
- 12 dimensions, 841 points (`takhanov-assylbekov-yun-2026`): largest cosine 0.4999999357, with 1382 pairs within 1e-7 of 1/2: too little slack.
- 11 dimensions, 604 points (`bianchi-et-al-2026`): the table's code has exact-looking coordinates. 496 of its points have all coordinates in 0, ±1/2, ±1. The other 108 have multiples of sqrt(2) in the last three coordinates, such as sqrt(2)/6 and 2 sqrt(2)/3. Inner products between the two kinds take values such as 1/4 + sqrt(2)/6, and 19704 pairs of points have inner product exactly 1/2. Integer vectors of one norm have rational cosines, so this code as given can't be a witness in any number of coordinates, and with so many pairs at exactly 1/2 it can't be rounded either. The 108 points have rational inner products with each other (0, ±1/2 and -1).

Deforming these three codes first, to gain slack before rounding, doesn't work either. Three cheap tests on a code: count the pairs near 1/2 against the degrees of freedom (n(d - 1) for n points in d dimensions, less d(d - 1)/2 for rotations of the whole code); solve by least squares the linear system asking every near-tight inner product to drop at unit rate under tangent moves of the points, and compare the size of the move with the gain; and minimize the penalty sum of max(0, cos - (1/2 - m))^2 over all pairs from the code, which reaches zero exactly when a nearby code has slack m. Each takes seconds to minutes with numpy and scipy (L-BFGS and LSQR).

- 841 points: 7358 pairs are within 1e-6 of 1/2, 7948 within 1e-5 and 12837 within 1e-3, against 9185 degrees of freedom. The 7948 can all be moved apart to first order, but the least-norm move is 1.6e4 times the gain at some point, so a slack of 1e-5 would take moves of about 0.16, far outside the first-order range and into the range where more pairs than degrees of freedom are in play. The penalty at m = 2.6e-7 was still positive after 30000 iterations.
- 593 points: 5005 pairs within 1e-6 and 8008 within 1e-5, against 5875 degrees of freedom. The linear system for the 5005 wasn't solved by 200000 LSQR iterations.
- 604 points: no small deformation makes it rational. It has 19704 pairs at exactly 1/2: 17088 among the 496 points, 1272 among the 108 and 1344 between the two kinds. The penalty's minimum stays within 4e-5 of the code, with weights between 0.33 and 1.22 on those pairs, so they carry an equilibrium stress that is positive on every pair, and a first-order motion that increases none of them must keep all of them. Apart from rotations of the whole code, the motions keeping all of them are 3-dimensional (the null space of the 19704 + 604 linear conditions has dimension 58 = 55 + 3): rotations of the last three coordinates of the 108 points alone. No tight pair between the two kinds has nonzero entries in those coordinates on both sides, so every such rotation R keeps every tight pair, and small ones keep the other pairs below 1/2 (the largest is 0.4857; random rotations reach 0.55 to 0.59). None of these codes is rational: the inner products between the two kinds are all rational only if sqrt(2) R is a rational matrix M, and M M^T = 2I has no rational solution in 3 dimensions, since det(M)^2 would be 8.

Pitfall: a sequential linear program for the same deformation (maximize the common gain over the near-tight pairs, about 10000 variables and 8000 rows for the 841 code) didn't finish one step in 400 to 600 s with either HiGHS method in scipy.

Ideas not tried: an exact description of the 593 and 841 configurations, which might give coordinates with the tight pairs at exactly 1/2. A rational code of 604 points would need another arrangement of the 108 points, not a deformation.

## The 604-point construction in 11 dimensions

- The Bianchi–Kwon–Pappu–Zou configuration has spherical covering radius arccos(1/√3), about 54.7356°. A 605th kissing point would require at least 60° of clearance, so improving this arrangement requires moving or replacing existing centers. [Proof and replay scripts](https://github.com/seshat1789/leaps-in-bounds/tree/9947773cae6785fc1552e238907d522bfcb523c2/research/kissing-number-11-604)
- Mixing the three [Station constructions](https://dualverse.ai/station/math/kissing-number-dimension-11/), their antipodes and the archived 582-point shell gives 1,332 candidate points, and the maximum in this pool is 604, proved by a partition into 604 cliques of mutually incompatible choices. It is attained by eight selections in four isometry classes. One of them has a different number of contacts from the published ones, and its covering radius is again below 60°. [Search limits, proofs and exact replays](https://github.com/seshat1789/leaps-in-bounds/tree/e5e39e30d93f76a893e7c0e888911a668bd7224d/research/kissing-number-11-604/mixing)

## Added points of another norm, in 19 and 21 dimensions

- `li-2026`'s added points have irrational cosines with the base. One weight per kind of entry can't give a single norm (reduce mod 5 in 21 dimensions, mod 3 for the diagonal points in 19), but letting a few entries differ slightly from the others does.
- In 19 dimensions, rounding each added point separately to a nearby integer point of the sphere failed: with almost all entries equal, moving eight coordinates by up to 3 reaches only a few thousand distinct norms. The paper's own weights leave no slack at some pairs, so the weights had to be optimized first.

## Adding points in 13 dimensions

- `zinoviev-ericson-1999`'s 1154 points replace 24 vectors of a 1130-point arrangement by 48 with irrational cosines, so they can't be integer vectors as given. Rotating the 48 together made them rational. Searching for rational replacements one shape at a time, with the other 1106 fixed, had found nothing: at squared norm 16 only the 24 original vectors fit, and at squared norm 64 the same, up to five nonzero entries among the first 12 coordinates.
- Keeping the 1106 core points allows exactly 48 further points, even if all of them can move to arbitrary heights: every allowable new point lies in one of 48 open spherical caps of radius 30 degrees, and each cap accepts at most one. The core is also collectively jammed up to rotation. [Proofs and exact replay scripts](https://github.com/seshat1789/leaps-in-bounds/tree/85b635ec4dbd2f8e1956dbcbfb862ae14f78ce2e/research/kissing-number-13-rational)
- This survives deletions. With any 1,105 of the 1,106 core points, at most 49 points can be added, and every completion of that size restores the deleted point. There are also two explicit 962-point subsets (both poles, all 288 middle-layer points, and the 672 horizontal points on 42 specified supports) that admit exactly 192 additions, so a search for a 1,155th point must move at least one point of each. [Deletion lists, proofs and replay commands](https://github.com/seshat1789/leaps-in-bounds/tree/0667749084b1c5138d7be35e606922a9dd267a80/research/kissing-number-13-rational/punctures)
