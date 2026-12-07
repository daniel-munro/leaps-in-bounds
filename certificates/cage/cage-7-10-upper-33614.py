"""n(7,10) <= 33614: the graph CD(5, Q, R, R) of Lazebnik, Ustimenko and Woldar (Electron. J. Combin. 4(2) (1997) #R13),
printed in sparse6.

D(5, q) (Lazebnik-Ustimenko) is bipartite on points (p1, p11, p12, p21, p22) and lines [l1, l11, l12, l21, l22] over GF(q),
a point and a line being adjacent when
    l11 - p11 = l1 p1,  l12 - p12 = l11 p1,  l21 - p21 = l1 p11,  l22 - p22 = l1 p12.
It is q-regular of girth at least 10 and connected for n = 5, so CD(5, q) = D(5, q). D(5, q, R, R) is the subgraph induced
on the points with p1 in R and the lines with l1 in R; it is |R|-regular, of girth at least 10 (here exactly 10, which the
checker verifies). Points come first, each in lexicographic order of its coordinates.
"""
import sys

Q, R = 7, set(range(7))

# GF(q): q prime, or q = 9 as GF(3)[i]/(i^2 + 1), element a + b i stored as a + 3 b
if Q == 9:
    def add(x, y):
        return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)

    def mul(x, y):
        a, b, c, d = x % 3, x // 3, y % 3, y // 3
        return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)
else:
    def add(x, y):
        return (x + y) % Q

    def mul(x, y):
        return x * y % Q


def main():
    rs = sorted(R)
    pts = [(p1, a, b, c, d) for p1 in rs for a in range(Q) for b in range(Q) for c in range(Q) for d in range(Q)]
    lid = {v: i for i, v in enumerate(pts)}  # lines use the same coordinate set, with l1 in R
    m = len(pts)
    n = 2 * m
    edges = []
    for i, (p1, p11, p12, p21, p22) in enumerate(pts):
        for l1 in rs:
            l11 = add(p11, mul(l1, p1))
            l12 = add(p12, mul(l11, p1))
            l21 = add(p21, mul(l1, p11))
            l22 = add(p22, mul(l1, p12))
            edges.append((i, m + lid[(l1, l11, l12, l21, l22)]))
    assert len(edges) == m * len(rs)
    # sparse6: edges sorted by larger end, then smaller end
    k = (n - 1).bit_length()
    bits = []
    cur = 0
    for b, a in sorted((b, a) for a, b in edges):
        if b == cur:
            bits.append(0)
        elif b == cur + 1:
            cur = b
            bits.append(1)
        else:
            cur = b
            bits.append(1)
            bits.extend((b >> (k - 1 - t)) & 1 for t in range(k))
            bits.append(0)
        bits.extend((a >> (k - 1 - t)) & 1 for t in range(k))
    pad = -len(bits) % 6
    if k < 6 and n == (1 << k) and pad >= k and cur < n - 1:
        bits.append(0)
        pad -= 1
    bits.extend([1] * pad)
    head = "~" + "".join(chr(63 + ((n >> s) & 63)) for s in (12, 6, 0))
    out = [":" + head]
    for t in range(0, len(bits), 6):
        v = 0
        for x in bits[t:t + 6]:
            v = 2 * v + x
        out.append(chr(63 + v))
    sys.stdout.write("".join(out) + "\n")


main()
