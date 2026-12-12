"""Print a 6-coloring of the integers 0 to 49 (P L + 1) - 1 with no
monochromatic arithmetic progression of length K = 7, so
W(6, 7) >= 49 (P L + 1) + 1.

Three product constructions, one on the other.

Xu's product gives a 4-coloring of 0 to P L - 1: P is a prime, and BASE is a
2-coloring of 0 to L - 1 with no monochromatic progression of length K (the
witness of van-der-waerden-2-7-lower-3704). Integer y gets the color
c = a + 2 b, where a is 0 if y mod P is 0 or a nonzero square mod P and 1
otherwise, and b is the color of floor(y / P) in BASE. A progression whose
difference isn't a multiple of P is broken by a, since no K cyclically
consecutive residues mod P have their nonzero members in one class (checked
below), and one whose difference is a multiple of P by b. One more integer,
P L, gets the color 1, which no other multiple of P has. This is the coloring
of van-der-waerden-4-7-lower-2284753.

Blankenship, Cummings and Taranchuk's product (Theorem 2.1 with the prime 7,
the largest at most K) is then applied twice. From an r-coloring with colors
0 to r - 1 it makes an (r + 1)-coloring of 7 times as many integers: 7 y + j,
for j from 0 to 6, gets (c + 1 + j) mod (r + 1), where c is the color of y.
Residue class j mod 7 never gets the color j mod (r + 1), and for r + 1 <= 7
every color is left out of some class, so a progression of 7 terms whose
difference isn't a multiple of 7, which meets every class, isn't
monochromatic. One whose difference is a multiple of 7 stays in one class,
where the colors are those of the smaller coloring along a progression,
renamed. The first application gives the coloring of
van-der-waerden-5-7-lower-15993265.

Prints the colors as digits, 49 P per line (49 on the last line).
"""

import sys

K, P, L = 7, 617, 3703

# The base coloring, 4 integers per hexadecimal digit
BASE = """
162c4db470a68f642a50887d85bf2d35589d3750d0846ef7d0779faa19f71f67678182e21b6a3315b611d06079b9be3be615
7e7b82fbdd8842c2bb2e46ab2d3f686f84429509bc59438b6c8d1a0b1626da385347b21528443ec2df969aac4e9ba8684237
7be83bcfd50cfb8fb3b3c0c1710db5198adb08e8303cdcdf1df30abf3dc17deec421615d972355969fb437c2214a84de2ca1
c5b6468d058b136d1c29a3d90a94221f616fcb4d56274dd434211bbdf41de7ea867dc7d9d9e060b886da8cc56d8474181e6e
6f8ef9855f9ee0bef76210b0aecb91aacb4fda1be110a5426f1650e2db234682c589b68e14d1ec854a110fb0b7e5a6ab13a6
ea1a108ddefa0ef3f5433ee3ececf0305c436d4662b6c23a0c0f3737c77cc2afcf705f7bb108585765c8d565a7ed0df08852
a1378b28716d91a34162c4db470a68f642a50887d85bf2d35589d3750d0846ef7d0779faa19f71f67678182e21b6a3315b61
1d06079b9be3be6157e7b82fbdd8842c2bb2e46ab2d3f686f84429509bc59438b6c8d1a0b1626da385347b21528443ec2df9
69aac4e9ba86842377be83bcfd50cfb8fb3b3c0c1710db5198adb08e8303cdcdf1df30abf3dc17deec421615d972355969fb
437c2214a84de2ca1c5b6468d2
"""
digits = "".join(BASE.split())
base = format(int(digits, 16), "b").zfill(4 * len(digits))[:L]
assert len(base) == L

# a for each residue mod P: 0 for 0 and the nonzero squares, 1 for the rest
a = [0] + [0 if pow(x, (P - 1) // 2, P) == 1 else 1 for x in range(1, P)]
for y in range(P):
    if len({a[(y + i) % P] for i in range(K) if (y + i) % P}) != 2:
        raise SystemExit("K consecutive residues in one class")


def expand(four):
    """The 49 colors per integer that the two products make of 4-colors."""
    five = [(c + 1 + j) % 5 for c in four for j in range(7)]
    return "".join(str((c + 1 + i) % 6) for c in five for i in range(7)) + "\n"


rows = [expand([a[r] + 2 * b for r in range(P)]) for b in (0, 1)]
out = sys.stdout
for c in base:
    out.write(rows[int(c)])
out.write(expand([1]))
