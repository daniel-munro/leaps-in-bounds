"""Print a 5-coloring of the integers 0 to 11^1 P T - 1 with no monochromatic
arithmetic progression of length K = 11, so W(5, 11) >= 11^1 P T + 1.

Product constructions on part of a base coloring, one on the other.

Xu's product gives a 4-coloring of 0 to P T - 1: P is a prime, and BASE is
the first 1017 of the 193941 integers of the 2-coloring of
van-der-waerden-2-11-lower-193942, which has no monochromatic progression
of length K (so neither has a part of it). Integer y gets the color
c = a + 2 b, where a is 0 if y mod P is 0 or a nonzero square mod P and 1
otherwise, and b is the color of floor(y / P) in BASE. A progression whose
difference isn't a multiple of P is broken by a, since no K cyclically
consecutive residues mod P have their nonzero members in one class (checked
below), and one whose difference is a multiple of P by b.

Blankenship, Cummings and Taranchuk's product (Theorem 2.1 with the prime
Q = 11, the largest at most K) is then applied once. From an r-coloring with
colors 0 to r - 1 it makes an (r + 1)-coloring of Q times as many integers:
Q y + j, for j from 0 to Q - 1, gets (c + 1 + j) mod (r + 1), where c is the
color of y. Residue class j mod Q never gets the color j mod (r + 1), and for
r + 1 <= Q every color is left out of some class, so a progression of K
terms whose difference isn't a multiple of Q, which meets every class, isn't
monochromatic. One whose difference is a multiple of Q stays in one class,
where the colors are those of the smaller coloring along a progression,
renamed.

T is the largest number of base integers for which the output, one line of
11^1 P colors for each, stays within the 200 MB that the checker reads.
"""

import sys

K, P, Q, M, T = 11, 17863, 11, 1, 1017

# The base coloring, 4 integers per hexadecimal digit
BASE = """
51641e5325ca41793a50d6fe47251cf03cfa5026855fd89f03482b5060d2996738d7c9eb50236f4ba70401ddd1f2e498677d
52b67aa810624a67957ae1a51e1d6de6d54c82a0cfbc05363e780ec943bcae18721337208095d031c97e8f52b5f74b5c1895
452fb90a0cfbaae735620b2a06fe1e0df4101cafce25ae45218a258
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
