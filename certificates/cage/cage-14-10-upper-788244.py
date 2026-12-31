"""A 14-regular graph of girth 10 on 788244 vertices.

Use the Hermitian chart of the split Cayley hexagon of order 13.
Remove 16224 mutually disjoint lines and replace each deleted line by a
perfect matching of its 14 incident points. The table gives the intercept
test and matching for each of the 14 directions. It was found by our own
search for disjoint lines followed by a search avoiding triangles of
matched transitions. The three coordinate maps are checked by the verifier.

Elements of F_169 are encoded by x + 13*y for x + i*y, i^2 = 2.
A point is (a,b,c,d) with a in F_13, b,c,d in F_121, up to F_13 scaling,
satisfying Tr(b*conj(d)) + Norm(c) = 2*a^2.
"""
import sys

q = 13
Q = q*q
k = q+1
H = q**3 + 1
INF = H*k
L = H*(q*q+q+1)
KAPPA = 65  # 5*i
LAMBDA = 1
DIR = [1+q*j for j in range(q)] + [q]

# intercept times Re(lambda*C/(B*kappa)), then seven pairs of normalized positions.
TABLE = [
    (1, (0,6, 1,5, 2,11, 3,13, 4,12, 7,9, 8,10)),
    (1, (0,6, 1,12, 2,7, 3,9, 4,8, 5,11, 10,13)),
    (5, (0,3, 1,5, 2,4, 6,13, 7,11, 8,10, 9,12)),
    (3, ()),
    (5, (0,9, 1,4, 2,11, 3,6, 5,8, 7,13, 10,12)),
    (5, (0,3, 1,6, 2,9, 4,7, 5,10, 8,12, 11,13)),
    (4, ()),
    (11, ()),
    (10, ()),
    (10, ()),
    (12, (0,1, 2,3, 4,13, 5,9, 6,11, 7,12, 8,10)),
    (10, (0,1, 2,13, 3,12, 4,8, 5,11, 6,7, 9,10)),
    (1, ()),
    (2, (0,2, 1,8, 3,9, 4,10, 5,12, 6,7, 11,13)),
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
    # b running along a line of F_13^2. If B=0 it is d that runs instead.
    h, e = divmod(v, k)
    row = []
    if h == H-1:
        for t in range(q):
            row.append(AT_ZERO+e*Q+parameter(e, a, t))
    else:
        z, r = divmod(h, q)  # z=C/B and r=Im(D/B)
        w = field(-7*N[z], r)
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


def build():
    # The H lines entirely at infinity each contain k scalar directions.
    remaining = L+H
    line = [-1]*(INF*q)
    mate = [-1]*L
    for v in range(INF):
        h, e = divmod(v, k)
        target, pairs = TABLE[e]
        slope = M[LAMBDA][M[h//q][I[KAPPA]]] % q if h != H-1 else 0
        for a in range(q):
            if (not pairs or a*slope % q != target):
                line[v*q+a] = remaining
                remaining += 1
                continue
            pts = through(v, a)
            lifted = [pts[a*t % q if t < q else q] for t in pairs]
            for x, y in zip(lifted[::2], lifted[1::2]):
                assert mate[x] == mate[y] == -1
                mate[x], mate[y] = y, x
    assert remaining == 788244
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
    for h in range(H):
        row(L+h, range(h*k, (h+1)*k))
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
    for h in range(H):
        yield L+inf_image[h*k]//k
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
    for params in [(1, M[M[q][KAPPA]][I[LAMBDA]], 0), (1, 0, 1), (2, 0, 0)]:
        out.write(" ".join(map(str, images(line, *params))).encode("ascii"))
        out.write(b"\n")


if __name__ == "__main__":
    main()
