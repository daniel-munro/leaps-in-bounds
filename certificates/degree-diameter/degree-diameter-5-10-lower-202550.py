"""Bhakar's metacyclic lift graph for N(5,10) >= 202550, from https://github.com/f4t4nt/degree-diameter-graphs/blob/937a820/graphs/deg5/dia10/construction.json,
rebuilt from its construction.json (reproduced below) and printed in sparse6.

Group Z_N x|_r Z_M = <x, y | x^N = y^M = 1, y x y^-1 = x^r>: x^i y^j is (i, j), index i + N j, and
(i1, j1)(i2, j2) = (i1 + r^j1 i2 mod N, j1 + j2 mod M). Words are multiplied left to right.
Cayley graph: g -- g s for each s in the connection set. Lift: vertex (v, g) has index v |G| + index(g);
a loop (v, s) joins (v, g) to (v, g s) and a link (u, v, s) joins (u, g) to (v, g s).
"""
import sys

SPEC = {'degree': 5, 'diameter': 10, 'order': 202550, 'construction': {'type': 'lift', 'group': {'type': 'metacyclic', 'N': 4051, 'M': 25, 'r': 4}, 'base_vertices': 2, 'loops': [[0, 'y^3'], [1, 'x^178 y^8']], 'links': [[0, 1, '1'], [0, 1, 'x y^2'], [0, 1, 'x^2122 y^15']]}}


def main():
    c = SPEC["construction"]
    N, M, r = c["group"]["N"], c["group"]["M"], c["group"]["r"]
    assert pow(r, M, N) == 1 % N
    rp = [pow(r, j, N) for j in range(M)]
    G = N * M

    def mul(a, b):
        return ((a[0] + rp[a[1]] * b[0]) % N, (a[1] + b[1]) % M)

    def word(w):
        out = (0, 0)
        for f in w.split():
            if f == "1":
                continue
            name, _, e = f.partition("^")
            e = int(e) if e else 1
            out = mul(out, (e % N, 0) if name == "x" else (0, e % M))
        return out

    edges = set()

    def join(su, sv, s):
        for j in range(M):
            for i in range(N):
                h = mul((i, j), s)
                a, b = su * G + i + N * j, sv * G + h[0] + N * h[1]
                if a != b:
                    edges.add((a, b) if a < b else (b, a))

    if c["type"] == "cayley":
        nb = 1
        for w in c["connection_set"]:
            join(0, 0, word(w))
    else:
        nb = c["base_vertices"]
        for v, w in c["loops"]:
            join(v, v, word(w))
        for u, v, w in c["links"]:
            join(u, v, word(w))
    n = nb * G
    assert n == SPEC["order"]
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    assert max(deg) <= SPEC["degree"], max(deg)
    # sparse6 (https://users.cecs.anu.edu.au/~bdm/data/formats.txt): edges sorted by larger end, then smaller end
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
            bits.extend((b >> (k - 1 - i)) & 1 for i in range(k))
            bits.append(0)
        bits.extend((a >> (k - 1 - i)) & 1 for i in range(k))
    pad = -len(bits) % 6
    if k < 6 and n == (1 << k) and pad >= k and cur < n - 1:
        bits.append(0)
        pad -= 1
    bits.extend([1] * pad)
    head = "~" + "".join(chr(63 + ((n >> s) & 63)) for s in (12, 6, 0)) if n < 258048 else \
        "~~" + "".join(chr(63 + ((n >> s) & 63)) for s in (30, 24, 18, 12, 6, 0))
    out = sys.stdout
    out.write(":" + head)
    for i in range(0, len(bits), 6):
        v = 0
        for t in bits[i:i + 6]:
            v = 2 * v + t
        out.write(chr(63 + v))
    out.write("\n")


main()
