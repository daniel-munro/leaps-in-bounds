"""A 12-regular graph of girth ten on 339562 vertices.

Adapted from RadarAI (yangyuwen-bri), Leaps in Bounds PR 1124.
The Hermitian chart, sparse6 writer and coordinate maps follow that
generator. The affine matchings are also taken from PR 1124.
We use one more matching on each of the q^2 horizontal lines with
zero finite slope. At the exceptional point we KEEP the central line.
On each chosen line through its points, the first entry of the star
row becomes adjacent to the common point, and the rest are paired in
order. Each row represents a perfect matching on one line. Lines in
one pencil share the common point. The sparse6 stream lists edges
only once, at the larger endpoint.
"""
import sys

q = 11
Q = q*q
k = q+1
H = q**3 + 1
INF = H*k
L = H*(q*q+q+1)
KAPPA = 13  # 2+i
DIR = [1+q*j for j in range(q)] + [q]

# intercept times Re(C/(B*kappa)), then six pairs of normalized positions.
TABLE = [
    (2, (0,9, 1,6, 2,5, 3,11, 4,10, 7,8)),
    (5, (0,3, 1,11, 2,8, 4,10, 5,6, 7,9)),
    (3, (0,4, 1,7, 2,9, 3,8, 5,6, 10,11)),
    (6, (0,6, 1,7, 2,4, 3,9, 5,10, 8,11)),
    (2, (0,1, 2,10, 3,4, 5,7, 6,9, 8,11)),
    (9, (0,11, 1,3, 2,10, 4,6, 5,9, 7,8)),
    (6, (0,10, 1,6, 2,11, 3,7, 4,8, 5,9)),
    (2, (0,5, 1,11, 2,9, 3,7, 4,8, 6,10)),
    (9, (0,7, 1,5, 2,6, 3,9, 4,8, 10,11)),
    (1, (0,8, 1,9, 2,6, 3,4, 5,10, 7,11)),
    (10, (0,2, 1,9, 3,11, 4,6, 5,7, 8,10)),
    (10, (0,8, 1,2, 3,4, 5,11, 6,9, 7,10)),
]


def field(x, y):
    return x % q + q*(y % q)


def product(a, b):
    y, x = divmod(a, q)
    v, u = divmod(b, q)
    return field(x*u + 2*y*v, x*v + y*u)


F = range(Q)
M = [[product(a, b) for b in F] for a in F]
A = [[field(a%q + b%q, a//q + b//q) for b in F] for a in F]
C = [field(a%q, -(a//q)) for a in F]
I = [0] + [M[a].index(1) for a in range(1, Q)]
N = [M[a][C[a]] for a in F]
Z = [M[KAPPA][M[C[b]][I[b]]] for b in DIR]
AT_ZERO = INF+(Q-1)*Q*q


def parameter(e, a, t):
    # Coordinate t on the affine line of direction e and intercept a.
    return field(a, t) if e == q else field(t, a+e*t)


def offset(e, u):
    return u % q if e == q else (u//q - e*(u%q)) % q


def through(v, a):
    # v is a point at infinity, a an intercept. The other q points have
    # b running along a line of F_11^2. If B=0 it is d that runs instead.
    h, e = divmod(v, k)
    row = []
    if h == H-1:
        for t in range(q):
            row.append(AT_ZERO+e*Q+parameter(e, a, t))
    else:
        z, r = divmod(h, q)  # z=C/B and r=Im(D/B)
        w = field(-6*N[z], r)
        u = Z[e]
        f = M[u][C[z]]
        for t in range(q):
            b = parameter(e, a, t)
            c = A[M[b][z]][M[q-1][u]]
            d = A[M[b][w]][f]
            if b:
                row.append(INF + ((b-1)*Q+c)*q + M[d][I[b]]//q)
            else:
                row.append(AT_ZERO+Z.index(c)*Q+d)
    row.append(v)
    return row


# A horizontal line contains all k infinity directions of a chart point.
PAIRS = (0, 8, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10)


def untouched(h):
    return h != H - 1 and M[h//q][I[KAPPA]] % q == 0


STAR = {
    (0, 0): (3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10),
    (0, 1): (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (0, 2): (5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
    (0, 3): (5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
    (0, 4): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (0, 5): (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (0, 6): (5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
    (0, 7): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (0, 8): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (0, 9): (6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10),
    (0, 10): (10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
    (1, 0): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (1, 1): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (1, 2): (4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10),
    (1, 3): (6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10),
    (1, 4): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (1, 5): (7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
    (1, 6): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (1, 7): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (1, 8): (6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10),
    (1, 9): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (1, 10): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (2, 0): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (2, 1): (6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10),
    (2, 2): (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (2, 3): (6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10),
    (2, 4): (5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
    (2, 5): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (2, 6): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (2, 7): (3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10),
    (2, 8): (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (2, 9): (7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
    (2, 10): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (3, 0): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (3, 1): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (3, 2): (10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
    (3, 3): (5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
    (3, 4): (5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
    (3, 5): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (3, 6): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (3, 7): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (3, 8): (4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10),
    (3, 9): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (3, 10): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (4, 0): (3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10),
    (4, 1): (3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10),
    (4, 2): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (4, 3): (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (4, 4): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (4, 5): (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (4, 6): (7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
    (4, 7): (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (4, 8): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (4, 9): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (4, 10): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (5, 0): (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (5, 1): (3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10),
    (5, 2): (6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10),
    (5, 3): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (5, 4): (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (5, 5): (4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10),
    (5, 6): (7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
    (5, 7): (10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
    (5, 8): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (5, 9): (5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
    (7, 0): (4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10),
    (7, 1): (3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10),
    (7, 2): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (7, 3): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (7, 4): (5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
    (7, 5): (6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10),
    (7, 6): (10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
    (7, 7): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (7, 8): (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (7, 9): (7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
    (7, 10): (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (8, 0): (7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
    (8, 1): (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (8, 2): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (8, 3): (7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
    (8, 4): (5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
    (8, 5): (3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10),
    (8, 6): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (8, 7): (4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10),
    (8, 8): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (8, 9): (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (8, 10): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (9, 0): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (9, 1): (5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
    (9, 2): (2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
    (9, 3): (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (9, 4): (10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
    (9, 5): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (9, 6): (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (9, 7): (7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
    (9, 8): (6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10),
    (9, 9): (3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10),
    (9, 10): (4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10),
    (10, 0): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (10, 1): (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (10, 2): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (10, 3): (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (10, 4): (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (10, 5): (10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
    (10, 6): (8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10),
    (10, 7): (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (10, 8): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
    (10, 9): (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (10, 10): (9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10),
}


def build():
    # The H lines entirely at infinity each contain k scalar directions.
    remaining = L
    line = [-1]*(INF*q)
    mate = [-1]*L
    # Store the pole edge only at its larger endpoint. Its smaller
    # endpoint can be used once for every deleted line in the pencil.
    def join(v, row):
        assert all(x > v and mate[x] == -1 for x in row)
        mate[row[0]] = v
        for x, y in zip(row[1::2], row[2::2]):
            mate[x], mate[y] = y, x

    for h in range(H):
        if not untouched(h):
            remaining += 1
            continue
        for i, j in zip(PAIRS[::2], PAIRS[1::2]):
            x, y = h*k+i, h*k+j
            mate[x], mate[y] = y, x
    for v in range(INF):
        h, e = divmod(v, k)
        target, pairs = TABLE[e]
        slope = M[h//q][I[KAPPA]] % q if h != H-1 else 0
        for a in range(q):
            if h == H-1 and (e, a) in STAR:
                pts = through(v, a)
                join(v, [pts[t] for t in STAR[e, a]])
                continue
            if a*slope % q != target:
                line[v*q+a] = remaining
                remaining += 1
                continue
            pts = through(v, a)
            lifted = [pts[a*t % q if t < q else q] for t in pairs]
            for x, y in zip(lifted[::2], lifted[1::2]):
                assert mate[x] == mate[y] == -1
                mate[x], mate[y] = y, x
    assert remaining == 339562
    return remaining, line, mate


def sparse(n, line, mate):
    width = (n-1).bit_length()
    jump = 1 << width
    out = bytearray([58, 126, 126])
    out.extend(63+((n >> i) & 63) for i in range(30, -1, -6))
    buf = bits = 0

    def put(x):
        nonlocal buf, bits
        buf = (buf << (width+1)) | x
        bits += width+1
        while bits >= 6:
            bits -= 6
            out.append(63+(buf >> bits))
            buf &= (1 << bits)-1

    prev = 0

    def row(v, adj):
        nonlocal prev
        inc = jump
        if v > prev+1:
            put(jump+v)
            inc = 0
        for u in adj:
            put(inc+u)
            inc = 0
        prev = v

    for v, u in enumerate(mate):
        if 0 <= u < v:
            row(v, (u,))
    nxt = L
    for h in range(H):
        if not untouched(h):
            row(nxt, range(h*k, (h+1)*k))
            nxt += 1
    for j, v in enumerate(line):
        if v >= 0:
            row(v, sorted(through(*divmod(j, q))))
    if bits:
        out.append(63+(buf << (6-bits))+(1 << (6-bits))-1)
    return out


def images(line, alpha, r, s):
    # (b,c,d) -> (alpha b, c+r b,
    #      (d-conj(r)c + (-Norm(r)/2 + i*s)b)/alpha).
    inv = I[alpha]
    inv2 = inv*inv % q
    neg = M[q-1][C[r]]
    inf_image = []
    for h in range(H):
        if h == H-1:
            hh = h
        else:
            z, t = divmod(h, q)
            zz = M[inv][A[z][r]]
            hh = zz*q + (t+s+M[neg][z]//q)*inv2 % q
        for e in range(k):
            inf_image.append(hh*k+e)
    yield from inf_image
    for b in range(1, Q):
        bb = M[alpha][b]
        for c in F:
            cc = A[c][M[r][b]]
            dt = s + M[neg][M[c][I[b]]]//q
            base = INF+((bb-1)*Q+cc)*q
            for t in range(q):
                yield base + (t+dt)*inv2 % q
    for e, u in enumerate(Z):
        for d in F:
            yield AT_ZERO+e*Q+M[inv][A[d][M[neg][u]]]
    horizontal = {h: L+i for i, h in enumerate(
        h for h in range(H) if not untouched(h))}
    for h in horizontal:
        yield horizontal[inf_image[h*k]//k]
    for j, v in enumerate(line):
        if v < 0:
            continue
        w, a = divmod(j, q)
        h, e = divmod(w, k)
        if h == H-1:
            a = (a + offset(e, M[neg][Z[e]]))*inv % q
        else:
            a = a*alpha % q
        yield line[inf_image[w]*q+a]


def main():
    n, line, mate = build()
    out = sys.stdout.buffer
    out.write(sparse(n, line, mate))
    out.write(b"\n")
    for params in [(1, 0, 1)]:
        out.write(" ".join(map(str, images(line, *params))).encode("ascii"))
        out.write(b"\n")


if __name__ == "__main__":
    main()
