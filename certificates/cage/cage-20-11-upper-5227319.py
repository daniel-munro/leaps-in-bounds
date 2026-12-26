"""Generator witness: the incidence graph of the split Cayley hexagon H(q), q prime, or a splice of it.

H(q) is (q+1)-regular of girth 12 on 2(q^6-1)/(q-1) vertices.  SPLICE chooses what is printed:
  "none"    H(q) itself;
  "vertex"  delete the point (infinity) and match its q+1 neighbours in pairs: N-1 vertices, girth 11;
  "edge"    delete the flag (infinity),[infinity] and match the q lines [k] with the q points (a) by k = a:
            N-2 vertices, girth 10.
Coordinates (Van Maldeghem, Generalized Polygons; De Kaey, Offer and Van Maldeghem 2006): a point
(a,l,a',l',x) is on the line [k,b,k',b',y] exactly when
    x = ka + b,  a' = ka^2 + b' + 2ab,  l = -ka^3 + y - 3a^2 b - 3ab',
    l' = k^2 a^3 + k' + 3ab^2 + 3ka^2 b - 3a'x - kl,
and the other points and lines are the prefixes, joined in the chain
(a,l,a',l',x) I [a,l,a',l'] I (a,l,a') I [a,l] I (a) I [inf] I (inf) I [k] I (k,b) I [k,b,k'] I (k,b,k',b') I [k,b,k',b',y].

Output: sparse6 on the first line, then one automorphism per line (root elations of G_2(q) fixing the
flag, chosen so that they keep the splice), in the format of the cage checker.
"""
import sys
import numpy as np

Q = 19
SPLICE = "vertex"

q = Q
SIZES = [q**5, q**4, q**3, q**2, q, 1]          # types 5 (all coordinates) down to 0 (infinity)
OFF = [sum(SIZES[:i]) for i in range(6)]
M = sum(SIZES)                                  # points; lines are M .. 2M-1
P = lambda i, idx: OFF[i] + idx                 # point of the i-th type, i = 0 (generic) .. 5 (infinity)
L = lambda i, idx: M + OFF[i] + idx             # line, same numbering


def digits(count, width):
    idx = np.arange(count, dtype=np.int64)
    return [(idx // q**(width - 1 - j)) % q for j in range(width)]


def number(coords):
    out = coords[0].copy()
    for c in coords[1:]:
        out *= q
        out += c
    return out


def edges():
    """all point-line incidences, as two arrays"""
    out = []
    n5, n4, n3, n2, n1 = q**5, q**4, q**3, q**2, q
    p5 = np.arange(n5, dtype=np.int64)
    a, l, a1, l1, x = digits(n5, 5)
    out.append((P(0, p5), L(1, p5 // q)))
    for k in range(q):
        b = (x - k * a) % q
        b1 = (a1 - k * a * a - 2 * a * b) % q
        y = (l + k * a * a * a + 3 * a * a * b + 3 * a * b1) % q
        k1 = (l1 - k * k * a * a * a - 3 * a * b * b - 3 * k * a * a * b + 3 * a1 * x + k * l) % q
        out.append((P(0, p5), L(0, number([np.full(n5, k, dtype=np.int64), b, k1, b1, y]))))
    l5 = np.arange(n5, dtype=np.int64)
    out.append((P(1, l5 // q), L(0, l5)))                                   # (k,b,k',b') on [k,b,k',b',y]
    p4 = np.arange(n4, dtype=np.int64)
    out.append((P(1, p4), L(2, p4 // q)))                                   # (k,b,k',b') on [k,b,k']
    out.append((P(2, p4 // q), L(1, p4)))                                   # (a,l,a') on [a,l,a',l']
    p3 = np.arange(n3, dtype=np.int64)
    out.append((P(2, p3), L(3, p3 // q)))                                   # (a,l,a') on [a,l]
    out.append((P(3, p3 // q), L(2, p3)))                                   # (k,b) on [k,b,k']
    p2 = np.arange(n2, dtype=np.int64)
    out.append((P(3, p2), L(4, p2 // q)))                                   # (k,b) on [k]
    out.append((P(4, p2 // q), L(3, p2)))                                   # (a) on [a,l]
    p1 = np.arange(n1, dtype=np.int64)
    one = np.zeros(n1, dtype=np.int64)
    out.append((P(4, p1), L(5, one)))                                       # (a) on [inf]
    out.append((P(5, one), L(4, p1)))                                       # (inf) on [k]
    out.append((P(5, one[:1]), L(5, one[:1])))                              # (inf) on [inf]
    return np.concatenate([e[0] for e in out]), np.concatenate([e[1] for e in out])


# ---- root elations: maps of the coordinates, each prefix depending only on the same prefix ----
def Ta(c):
    return (lambda a, l, a1, l1, x: (a + c, l, a1, l1, x),
            lambda k, b, k1, b1, y: (k, b - k * c, k1 - k * k * c**3 - 3 * c * b * b + 3 * k * b * c * c,
                                     b1 - 2 * b * c + k * c * c, y + k * c**3 - 3 * b * c * c + 3 * c * b1))


def Tk(c):
    return (lambda a, l, a1, l1, x: (a, l - c * a**3, a1 + c * a * a, l1 - c * c * a**3 - 3 * a * a1 * c - c * l, x + c * a),
            lambda k, b, k1, b1, y: (k + c, b, k1, b1, y))


def Tx(c):
    return (lambda a, l, a1, l1, x: (a, l - 3 * a * a * c, a1 + 2 * a * c, l1 - 3 * a1 * c - 3 * a * c * c, x + c),
            lambda k, b, k1, b1, y: (k, b + c, k1, b1, y))


def Ta1(c):
    return (lambda a, l, a1, l1, x: (a, l - 3 * a * c, a1 + c, l1, x),
            lambda k, b, k1, b1, y: (k, b, k1 + 3 * c * b, b1 + c, y))


def Tl(c):
    return (lambda a, l, a1, l1, x: (a, l + c, a1, l1, x),
            lambda k, b, k1, b1, y: (k, b, k1 + k * c, b1, y + c))


def Tl1(c):
    return (lambda a, l, a1, l1, x: (a, l, a1, l1 + c, x),
            lambda k, b, k1, b1, y: (k, b, k1 + c, b1, y))


def permutation(maps):
    """the action on all 2M vertices of a composition of root elations, given as a list"""
    out = np.arange(2 * M, dtype=np.int64)
    # where the prefixes of width 5, 4, 3, 2, 1 of the point coordinates and of the line coordinates live
    chains = ((P(0, 0), L(1, 0), P(2, 0), L(3, 0), P(4, 0)), (L(0, 0), P(1, 0), L(2, 0), P(3, 0), L(4, 0)))
    for side, chain in enumerate(chains):
        coords = digits(q**5, 5)
        for m in maps:
            coords = [v % q for v in m[side](*coords)]
        for target, width in zip(chain, (5, 4, 3, 2, 1)):
            sel = slice(0, q**5, q**(5 - width))                             # all later coordinates zero
            out[target:target + q**width] = target + number([c[sel] for c in coords[:width]])
    return out


def sparse6(n, keys):
    """keys: sorted hi*n+lo of the edges; yields the line in pieces"""
    width = max(1, (n - 1).bit_length())
    head = bytearray(b":")
    if n < 63:
        head.append(63 + n)
    elif n < 258048:
        head.append(126)
        head.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    yield bytes(head)
    hi, lo = keys // n, keys % n
    prev = np.empty_like(hi)
    prev[0] = 0
    prev[1:] = hi[:-1]
    jump = hi > prev + 1
    count = 1 + jump.astype(np.int64)
    end = np.cumsum(count)
    tokens = np.empty(int(end[-1]), dtype=np.int64)
    last = end - 1
    tokens[last] = (((hi == prev + 1).astype(np.int64)) << width) | lo
    tokens[last[jump] - 1] = (1 << width) | hi[jump]
    del hi, lo, prev, jump, count, end, last
    shifts = np.arange(width, -1, -1, dtype=np.int64)
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
    chunk = 6 * 500_000
    for first in range(0, len(tokens), chunk):
        part = tokens[first:first + chunk]
        bits = ((part[:, None] >> shifts) & 1).astype(np.uint8).ravel()
        if len(bits) % 6:                                                    # only the last piece
            bits = np.concatenate([bits, np.ones(6 - len(bits) % 6, dtype=np.uint8)])
        yield (bits.reshape(-1, 6) @ weights + 63).astype(np.uint8).tobytes()


def main():
    u, v = edges()
    gone = np.zeros(2 * M, dtype=bool)
    extra = []
    if SPLICE == "vertex":
        gone[P(5, 0)] = True
        around = [L(4, k) for k in range(q)] + [L(5, 0)]
        extra = [(around[i], around[i + 1]) for i in range(0, q + 1, 2)]
        autos = [[Ta(1)], [Tx(1)], [Ta1(1)], [Tl(1)], [Tl1(1)]]
    elif SPLICE == "edge":
        gone[P(5, 0)] = gone[L(5, 0)] = True
        extra = [(P(4, t), L(4, t)) for t in range(q)]
        autos = [[Ta(1), Tk(1)], [Tx(1)], [Ta1(1)], [Tl(1)], [Tl1(1)]]
    else:
        autos = [[Ta(1)], [Tk(1)], [Tx(1)], [Ta1(1)], [Tl(1)], [Tl1(1)]]
    keep = ~(gone[u] | gone[v])
    u, v = u[keep], v[keep]
    if extra:
        u = np.concatenate([u, np.array([e[0] for e in extra], dtype=np.int64)])
        v = np.concatenate([v, np.array([e[1] for e in extra], dtype=np.int64)])
    new = np.cumsum(~gone, dtype=np.int64) - 1
    n = int(new[-1]) + 1
    u, v = new[u], new[v]
    keys = np.maximum(u, v) * n + np.minimum(u, v)
    del u, v, keep
    keys.sort()
    out = sys.stdout.buffer
    for piece in sparse6(n, keys):
        out.write(piece)
    out.write(b"\n")
    del keys
    kept = np.flatnonzero(~gone)
    for maps in autos:
        image = new[permutation(maps)[kept]]
        out.write(" ".join(map(str, image.tolist())).encode("ascii"))
        out.write(b"\n")
    out.flush()


if __name__ == "__main__":
    main()
