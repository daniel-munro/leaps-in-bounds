# Kissing numbers

Notes on constructing witnesses for lower bounds. A witness is a set of integer vectors of one squared norm (see the [certificates README](../certificates/README.md)), and the checker caps coordinates at 2^20 in absolute value.

## Rounding codes that have slack

Henry Cohn's table of spherical codes (https://spherical-codes.org) gives coordinates in floating point. When a code's largest cosine is clearly below 1/2, it needs no exact coordinates: each point x can be replaced by an integer point on the sphere of squared norm R^2 near R x.

To find such a point: round R x, set aside the coordinate that is largest in absolute value, move eight of the others by -3 to 3 each (7^8 combinations), keep the combinations for which R^2 minus the sum of the other squares is a perfect square, and take the one nearest to R x. With R = 100000, every point of the two codes below had one within 5.3 of R x, which moves a cosine by about 1e-4 at most. Each code took about half a minute with numpy.

- 11 dimensions, 592 points (largest cosine 0.499665577095 in the table): largest cosine 0.4997163 after rounding ([certificate](../certificates/kissing-number/kissing-number-11-lower-592.yml)).
- 12 dimensions, 840 points (largest cosine 0.498995651605 in the table): largest cosine 0.4990468 after rounding ([certificate](../certificates/kissing-number/kissing-number-12-lower-840.yml)).

The table credits both codes to Vadim Borisov, 2026. They are not the constructions that first gave these sizes (`ganzhinov-2022` and `leech-sloane-1970`), only codes with the same number of points.

Codes with too little slack can't be handled this way. Rounding moves a cosine by about 5 / R, which is about 5e-6 even with coordinates near the cap of 2^20.

- 11 dimensions, 593 points (`novikov-et-al-2025`): the table's code has largest cosine 0.4999997274, a slack of 2.7e-7: too coarse.
- 12 dimensions, 841 points (`takhanov-assylbekov-yun-2026`): largest cosine 0.4999999357, with 1382 pairs within 1e-7 of 1/2: too little slack.
- 11 dimensions, 604 points (`bianchi-et-al-2026`): the table's code has exact-looking coordinates. 496 of its points have all coordinates in 0, ±1/2, ±1. The other 108 have multiples of sqrt(2) in the last three coordinates, such as sqrt(2)/6 and 2 sqrt(2)/3. Inner products between the two kinds take values such as 1/4 + sqrt(2)/6, and 19704 pairs of points have inner product exactly 1/2. Integer vectors of one norm have rational cosines, so this code as given can't be a witness in any number of coordinates, and with so many pairs at exactly 1/2 it can't be rounded either. The 108 points have rational inner products with each other (0, ±1/2 and -1).

Ideas not tried: for the 593 and 841 codes, picking among several nearby sphere points for each vector so that the tightest pairs all move apart, or finding an exact description of the configurations. For the 604 code, whether it can be deformed into a rational one wasn't examined.

## Leech and Sloane's layered arrangements in 13 to 15 dimensions

The local arrangements P13a, P14b and P15a of `leech-sloane-1971` (section 4.3) have integer coordinates once doubled, except that the last coordinate of P14b is a multiple of sqrt(3) and that of P15a a multiple of sqrt(2). Dividing that coordinate by the root and writing it three times (twice) keeps every inner product and the dimension of the span, as in the 510-point construction in 10 dimensions, so all fit in 16 integer coordinates.

- 13 dimensions, 1130 points: [certificate](../certificates/kissing-number/kissing-number-13-lower-1130.yml).
- 14 dimensions, 1582 points: builds and passes the same checks.
- 15 dimensions, 2564 points: [certificate](../certificates/kissing-number/kissing-number-15-lower-2564.yml).

Ingredients, all from the paper: the (12, 144, 4) code made of the Steiner system S(5, 6, 12) (sums of pairs of rows of the 12 x 12 Hadamard matrix of section 2.6, and their complements) and twelve loose codewords, whose six pairs were chosen with three inside the central hexad and three outside it; the Steiner system S(3, 4, 14) from the 13 base tetrads of section 4.3 under the permutation of order 7; and shortened extended Hamming codes for the adjacent layers. A check of the pairwise inner products suggests that the adjacent layers need only a binary code of minimum distance 4 on one side and a translate of it by a word of weight 2 on the other.

## Ganzhinov's configuration in 14 dimensions

The 1932-point configuration of `ganzhinov-2022` (section 5.5) has inner products 0, ±1/4, ±1/2 and -1, and comes out in 14 integer coordinates directly: write C^7 as seven real parts and seven imaginary parts and scale by 2 sqrt(2) ([certificate](../certificates/kissing-number/kissing-number-14-lower-1932.yml)).

The paper splits the 126 roots of E7 into nine cross polytopes, B0 (the coordinate axes) and B1 to B8, without listing B1 to B8. With the roots as in the paper, the other 56 lines contain 64 sets of seven orthogonal lines, and there are 64 ways to split the 56 lines into eight such sets. All 64 give a valid configuration of 1932 vectors.

## Reweighting Li's added points in 19 and 21 dimensions

Both constructions of `li-2026` add points of a different norm to an integer base of squared norm 8, so their cosines with the base are irrational. Keeping the base, the words and the sign patterns, and changing only the weights of the added points, gives integer witnesses of one norm.

- 21 dimensions (Section 3). The 3840 added vectors have entries 2 on a line and 3 elsewhere, squared norm 164, and cosines with the base involving sqrt(82). The paper's argument needs only the ratio a/b of the entry on the line to the others to lie between sqrt(2/5) (against the octad vectors) and 2/3 (pairs whose lines and difference are three lines not through one point). With two values, one norm would need 5a^2 + 16b^2 = 8s^2, which has no rational solutions (reduce mod 5), but letting a few entries differ by one is enough: with the base scaled by 250, the weights 108, 108, 108, 108, 107 on the line and 166 elsewhere, except 167 on the last three coordinates, give squared norm 500000 for every vector and inner products at most 250000 ([certificate](../certificates/kissing-number/kissing-number-21-lower-31560.yml)). A search over weights of this shape (a or a + 1 on the line and b or b ± 1 elsewhere, assigned in coordinate order, checked against the roots, the octads and every pair of added vectors) found none for s below 250, and several above it.
- 19 dimensions (Section 4). The axis points (head entries 1 and one entry mu, tail 2 f_k) and diagonal points (head entries 1, tail sqrt(2/3) times a sign vector) have squared norms 19 + mu^2 and 18. Every inner product involving them is an integer combination of products of five weights: h and m for the unmarked and marked head entries and tau for the tail of axis points, h' and p for the head and tail of diagonal points. Collecting the combinations that occur (51, 15, 46, 18 and 19 for body-axis, body-diagonal, axis-axis, axis-diagonal and diagonal-diagonal pairs) turns the choice of weights into a small optimization. With the base at squared norm 8, the paper's weights leave about 3e-6 of slack in cosine at body-axis pairs and none at body-diagonal pairs. Optimizing all five weights, with the tail of the axis points no longer tied to twice its head entry, gives about 6e-5 of slack at every pair with an added point. One weight per kind can't give one norm exactly (for the diagonal points, 16h'^2 + 3p^2 = 8s^2 has no rational solutions, reduce mod 3), so the integer entries are the weights times s plus fixed deviations of at most 6 per coordinate, chosen so that the norms match. Rounding each point separately to a nearby integer point of the sphere failed here: with almost all entries equal, moving eight coordinates by up to 3 reaches only a few thousand distinct norms. Scanning s down from 2^19, the first s with deviations of at most 6 for both kinds was 517021 ([certificate](../certificates/kissing-number/kissing-number-19-lower-12460.yml)). The largest cosine of a pair with an added point is 0.49996.

## Not reached

- 13 dimensions, 1154 points (`zinoviev-ericson-1999`, Theorem 1). The Russian original downloads from mathnet.ru's full-text link (`getFT.phtml?jrnid=ppi&paperid=457&what=fullt`) returned the PDF, which has a text layer. The construction is P13a's 1130 contacts with the 24 vectors ±e_i of the central layer replaced by the 48 vectors (±(sqrt(3)/2) e_i, ±1/2):
  - 816 vectors: ±1/2 on the blocks of a (12, 4, 4) constant-weight code with 51 words.
  - 288 vectors: a (12, 144, 4) code as ±1/4 entries, with last coordinate ±1/2.
  - 48 vectors: the replacements above.
  - 2 vectors: ±e_13.

  Between the 288 and the 48, the cosines are ±sqrt(3)/8 ± 1/4. Those are irrational, so the configuration can't be given as integer vectors in any number of coordinates. A rational replacement for the 48 was searched for, with the other 1106 vectors of the 1130 certificate held fixed and every inner product checked exactly:
  - At squared norm 16 (the certificate's scale), all integer vectors in 13 coordinates were enumerated. The only ones compatible with the 1106 are the 24 ±4e_i.
  - At squared norm 64, the search covered every last coordinate t with |t| <= 4 and up to five nonzero entries among the first 12 coordinates. Again only ±8e_i fit.
  - Shapes that would fit if the code allowed them: (2, 2, 2 | 2) at norm 16, or (6, 2, 2, 2 | 4) at norm 64. Each needs the 144-word code to miss a sign pattern and its negation on some 3 or 4 coordinates. The certificate's code shows all 16 patterns on every 4 coordinates. On 3 coordinates no (12, 144, 4) code can miss two patterns, since the other six would average 24 words each, above A(9, 4) = 20.
  - Not tried: supports of six or more at norm 64, larger scales, and other placements of the 144-word code relative to the 51 blocks. The paper treats the two codes as independent, while the certificate derives the blocks from the code.
- 14 dimensions, 1606 points (Theorem 2 of the same paper): the same scheme, with mixed irrational coordinates (last coordinates sqrt(3)/4 and 1/2, and sqrt(3)/2 e_i). It is below Ganzhinov's 1932 anyway.
