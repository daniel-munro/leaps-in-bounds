"""Print a 5-coloring of the integers 0 to 7^1 P T - 1 with no monochromatic
arithmetic progression of length K = 10, so W(5, 10) >= 7^1 P T + 1.

Product constructions on part of a base coloring, one on the other.

Xu's product gives a 4-coloring of 0 to P T - 1: P is a prime, and BASE is
the first 2485 of the 103474 integers of the 2-coloring of
van-der-waerden-2-10-lower-103475, which has no monochromatic progression
of length K (so neither has a part of it). Integer y gets the color
c = a + 2 b, where a is 0 if y mod P is 0 or a nonzero square mod P and 1
otherwise, and b is the color of floor(y / P) in BASE. A progression whose
difference isn't a multiple of P is broken by a, since no K cyclically
consecutive residues mod P have their nonzero members in one class (checked
below), and one whose difference is a multiple of P by b.

Blankenship, Cummings and Taranchuk's product (Theorem 2.1 with the prime
Q = 7, the largest at most K) is then applied once. From an r-coloring with
colors 0 to r - 1 it makes an (r + 1)-coloring of Q times as many integers:
Q y + j, for j from 0 to Q - 1, gets (c + 1 + j) mod (r + 1), where c is the
color of y. Residue class j mod Q never gets the color j mod (r + 1), and for
r + 1 <= Q every color is left out of some class, so a progression of K
terms whose difference isn't a multiple of Q, which meets every class, isn't
monochromatic. One whose difference is a multiple of Q stays in one class,
where the colors are those of the smaller coloring along a progression,
renamed.

T is the largest number of base integers for which the output, one line of
7^1 P colors for each, stays within the 200 MB that the checker reads.
"""

import sys

K, P, Q, M, T = 10, 11497, 7, 1, 2485

# The base coloring, 4 integers per hexadecimal digit
BASE = """
05375f2b63ef18cf2d0ab8ae5284e4bf09a640c88a9599ed27198520ac60cefa11c39d783544b1c1859993238286f9e6483a
478691625804c9b52c50e1acabcd5356a15a87f73b954b337525ce07a407c46396d2860f491f9419d139fad7f82925c05e98
343fc579d617785927c51430b5d28f621db02645ac079ca5c8dfa4f6764a363dcd06228d817bfb7a5f9f9732349a4b4b7e32
1827f5ac116a8870547ba470784ec228b719d12c54ae659702ab823142d3f6061f83afc8a32ebfd51dd61d72a55067b8c684
0e354ebaa1372e97f36d067e2fc067875d3ee56256755e51df27a35d95bf280817f7ca110928217798a1407e96b48873f1d0
f2ebcd35eb6d2f7c349c5f2c5be7a1f31129481c90f684427e8fbfde3a9963bfd7fa822e0e5d0f21d6d9209b75db6aa95a18
03c1596fef76ddb5075668
"""
digits = "".join(BASE.split())
base = format(int(digits, 16), "b").zfill(4 * len(digits))[:T]
assert len(base) == T

# a for each residue mod P: 0 for 0 and the nonzero squares, 1 for the rest
a = [0] + [0 if pow(x, (P - 1) // 2, P) == 1 else 1 for x in range(1, P)]
for y in range(P):
    if len({a[(y + i) % P] for i in range(K) if (y + i) % P}) != 2:
        raise SystemExit("K consecutive residues in one class")

rows = []
for b in (0, 1):
    colors = [a[r] + 2 * b for r in range(P)]
    for level in range(M):
        colors = [(c + 1 + j) % (5 + level) for c in colors for j in range(Q)]
    rows.append("".join(map(str, colors)) + "\n")
out = sys.stdout
for c in base:
    out.write(rows[int(c)])
