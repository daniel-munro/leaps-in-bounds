# Kissing numbers

Notes on certifying the lower bounds. A witness is a set of integer vectors of one squared norm (see the [certificates README](../certificates/README.md)), and the checker caps coordinates at 2^20 in absolute value.

## Rounding codes that have slack

Henry Cohn's table of spherical codes (https://spherical-codes.org) gives coordinates in floating point. When a code's largest cosine is clearly below 1/2, it needs no exact coordinates: each point x can be replaced by an integer point on the sphere of squared norm R^2 near R x.

To find such a point: round R x, set aside the coordinate that is largest in absolute value, move eight of the others by -3 to 3 each (7^8 combinations), keep the combinations for which R^2 minus the sum of the other squares is a perfect square, and take the one nearest to R x. With R = 100000, every point of the two codes below had one within 5.3 of R x, which moves a cosine by about 1e-4 at most. Each code took about half a minute with numpy.

- 11 dimensions, 592 points (largest cosine 0.499665577095 in the table): certified as [kissing-number-11-lower-592](../certificates/kissing-number/kissing-number-11-lower-592.yml), with largest cosine 0.4997163 after rounding.
- 12 dimensions, 840 points (largest cosine 0.498995651605 in the table): certified as [kissing-number-12-lower-840](../certificates/kissing-number/kissing-number-12-lower-840.yml), with largest cosine 0.4990468 after rounding.

The table credits both codes to Vadim Borisov, 2026. They are not the constructions that first gave these bounds (`ganzhinov-2022` and `leech-sloane-1970`), only codes with the same number of points.

## Leech and Sloane's layered arrangements in 13 to 15 dimensions

The local arrangements P13a, P14b and P15a of `leech-sloane-1971` (section 4.3) have integer coordinates once doubled, except that the last coordinate of P14b is a multiple of sqrt(3) and that of P15a a multiple of sqrt(2). Dividing that coordinate by the root and writing it three times (twice) keeps every inner product and the dimension of the span, as in the 510-point certificate in 10 dimensions, so both fit in 16 integer coordinates.

- 13 dimensions, 1130: [kissing-number-13-lower-1130](../certificates/kissing-number/kissing-number-13-lower-1130.yml).
- 14 dimensions, 1582: [kissing-number-14-lower-1582](../certificates/kissing-number/kissing-number-14-lower-1582.yml).
- 15 dimensions, 2564: [kissing-number-15-lower-2564](../certificates/kissing-number/kissing-number-15-lower-2564.yml).

Ingredients, all from the paper: the (12, 144, 4) code made of the Steiner system S(5, 6, 12) (sums of pairs of rows of the 12 x 12 Hadamard matrix of section 2.6, and their complements) and twelve loose codewords, whose six pairs were chosen with three inside the central hexad and three outside it; the Steiner system S(3, 4, 14) from the 13 base tetrads of section 4.3 under the permutation of order 7; and shortened extended Hamming codes for the adjacent layers. A check of the pairwise inner products suggests that the adjacent layers need only a binary code of minimum distance 4 on one side and a translate of it by a word of weight 2 on the other.

## Records in 11 to 14 dimensions that are not certified

As read on 2026-12-03:

- 11 dimensions, 604 points (`bianchi-et-al-2026`). The table's code has exact-looking coordinates. 496 of its points have all coordinates in 0, ±1/2, ±1. The other 108 have multiples of sqrt(2) in the last three coordinates, such as sqrt(2)/6 and 2 sqrt(2)/3. Inner products between the two kinds take values such as 1/4 + sqrt(2)/6, and 19704 pairs of points have inner product exactly 1/2. Integer vectors of one norm have rational cosines, so this code as given can't be a witness, in any number of coordinates, and with so many pairs at exactly 1/2 it can't be rounded either. The 108 points have rational inner products with each other (0, ±1/2 and -1). Whether the code can be deformed into a rational one wasn't examined.
- 11 dimensions, 593 points (`novikov-et-al-2025`). The table's code has largest cosine 0.4999997274, so its slack is 2.7e-7. Rounding as above moves a cosine by about 5 / R, which is about 5e-6 even with coordinates near the cap of 2^20: too coarse.
- 12 dimensions, 841 points (`takhanov-assylbekov-yun-2026`). The table's code has largest cosine 0.4999999357, and 1382 pairs are within 1e-7 of 1/2. Too little slack, as for 593.
- 13 dimensions, 1154 points, and 14 dimensions, 1606 points (`zinoviev-ericson-1999`). The table has no coordinates for these sizes, and the paper wasn't read: its page on mathnet.ru refused an automated download.
- 14 dimensions, 1932 points (`ganzhinov-2022`). The table has no coordinates for it. Not attempted from the paper.

Ideas not tried: for 593 and 841, picking among several nearby sphere points for each vector so that the tightest pairs all move apart, or an exact description of the configurations. For 1154 and 1606, the constructions of `zinoviev-ericson-1999` are from codes and may have integer coordinates as they stand. For 1932, if the inner products of Ganzhinov's configuration are rational or lie in one quadratic field, the method used for the 510-point certificate may apply.
