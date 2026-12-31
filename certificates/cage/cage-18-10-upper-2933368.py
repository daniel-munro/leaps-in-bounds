"""An 18-regular graph on 2933368 vertices.

Adapted by OpenAI Codex for Alark (nbcctwya) from RadarAI's Hermitian
chart and sparse6 writer in daniel-munro/leaps-in-bounds PR 1125.
The direction and matching data were found by a new packing search
and a tabu search over the forbidden triples of pairs on H(17).

Elements x+i*y of F_289, with i^2=3, are encoded as x+17*y.
KAPPA=6 has norm 2. At nonzero slope we delete 18
orbits of pairwise disjoint lines. The same matching is used on 289 additional lines at infinity.
Extending PR 1147, we also delete the central line and delete the 17 other lines
through each of its 18 points. These 17 lines share that point.
We match it to a transversal, then reflect the remaining points.
"""
import sys

q = 17
Q = q*q
k = q+1
H = q**3 + 1
INF = H*k
L = H*(q*q+q+1)
KAPPA = 6
LAMBDA = 1
DIR = [1+q*j for j in range(q)] + [q]

# A nonzero target and nine pairs of normalized positions per orbit.
TABLE = [
    (1, (11, 14, 4, 10, 16, 17, 0, 7, 9, 13, 8, 15, 3, 5, 2, 12, 1, 6)),
    (1, (6, 11, 5, 17, 10, 14, 3, 7, 4, 12, 0, 13, 1, 15, 2, 9, 8, 16)),
    (4, (12, 14, 2, 10, 5, 16, 9, 17, 8, 11, 7, 13, 1, 15, 0, 6, 3, 4)),
    (10, (7, 8, 14, 15, 4, 11, 6, 13, 2, 12, 0, 9, 1, 10, 3, 16, 5, 17)),
    (12, (14, 17, 11, 13, 7, 8, 6, 9, 2, 15, 4, 10, 0, 1, 3, 16, 5, 12)),
    (9, (12, 16, 11, 13, 7, 8, 5, 15, 4, 6, 1, 9, 0, 17, 10, 14, 2, 3)),
    (11, (12, 14, 10, 11, 6, 13, 1, 17, 4, 8, 3, 5, 7, 15, 2, 9, 0, 16)),
    (9, (16, 17, 9, 10, 3, 7, 6, 11, 4, 14, 2, 12, 5, 13, 1, 15, 0, 8)),
    (14, (8, 16, 9, 10, 5, 17, 7, 13, 4, 14, 3, 6, 1, 12, 2, 15, 0, 11)),
    (5, (5, 15, 12, 17, 2, 16, 1, 14, 0, 4, 6, 13, 7, 9, 8, 11, 3, 10)),
    (10, (12, 17, 6, 9, 8, 15, 7, 14, 2, 16, 1, 13, 4, 11, 3, 5, 0, 10)),
    (8, (11, 13, 12, 16, 8, 15, 6, 17, 1, 9, 2, 5, 4, 10, 3, 7, 0, 14)),
    (10, (10, 14, 9, 16, 7, 13, 8, 11, 4, 6, 2, 17, 3, 15, 0, 12, 1, 5)),
    (7, (12, 14, 7, 10, 9, 15, 16, 17, 6, 13, 3, 4, 5, 11, 1, 8, 0, 2)),
    (9, (8, 16, 11, 17, 7, 10, 13, 14, 2, 12, 3, 4, 0, 15, 1, 5, 6, 9)),
    (15, (13, 14, 7, 10, 1, 9, 6, 12, 0, 5, 8, 11, 2, 15, 4, 16, 3, 17)),
    (1, (12, 14, 0, 3, 6, 7, 2, 16, 8, 10, 9, 13, 4, 11, 5, 15, 1, 17)),
    (1, (5, 17, 12, 13, 9, 10, 8, 15, 1, 3, 11, 14, 2, 4, 0, 16, 6, 7)),
]
AT_SLOPE_ZERO = (12, 17, 8, 16, 3, 10, 14, 15, 6, 13, 1, 11, 5, 9, 2, 4, 0, 7)
AT_POLE = (0, 2, 1, 5, 3, 13, 4, 8, 6, 10, 7, 11, 9, 12, 14, 16, 15, 17)
PORT = (5, 2, 5, 14, 3, 12, 14, 0, 14, 13, 10, 10, 9, 13, 8, 5, 1, 8)


def field(x, y):
    return x % q + q*(y % q)


def product(a, b):
    y, x = divmod(a, q)
    v, u = divmod(b, q)
    return field(x*u + 3*y*v, x*v + y*u)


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
    # b running along a line of F_17^2. If B=0 it is d that runs instead.
    h, e = divmod(v, k)
    row = []
    if h == H-1:
        for t in range(q):
            row.append(AT_ZERO+e*Q+parameter(e, a, t))
    else:
        z, r = divmod(h, q)  # z=C/B and r=Im(D/B)
        w = field(-9*N[z], r)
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
    remaining = L
    line = [-1]*(INF*q)
    mate = [-1]*L
    full = [-1]*H
    for h in range(H):
        if h == H-1:
            pairs = AT_POLE
        elif M[LAMBDA][M[h//q][I[KAPPA]]] % q == 0:
            pairs = AT_SLOPE_ZERO
        else:
            pairs = ()
        if not pairs:
            full[h] = remaining
            remaining += 1
        for a, b in zip(pairs[::2], pairs[1::2]):
            x, y = h*k+a, h*k+b
            assert mate[x] == mate[y] == -1
            mate[x], mate[y] = y, x
    for v in range(INF):
        h, e = divmod(v, k)
        if h == H-1:
            # Through each pole v delete all q incident noncentral lines.
            # The transversal meets each line at one point. Join it to v.
            # Reflect the other q-1 points in that transversal point.
            S = parameter(e, 1, PORT[e])
            base = AT_ZERO+e*Q
            for t in range(q):
                center = M[t][S]
                assert mate[base+center] == -1
                mate[base+center] = v
                for j in range(1, (q+1)//2):
                    x = base+A[center][M[j][DIR[e]]]
                    y = base+A[center][M[q-j][DIR[e]]]
                    assert mate[x] == mate[y] == -1
                    mate[x], mate[y] = y, x
            continue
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
    assert remaining == 2933368
    return remaining, line, mate, full


def sparse(n, line, mate, full):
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
        if full[h] >= 0:
            row(full[h], range(h*k, (h+1)*k))
    for j, v in enumerate(line):
        if v >= 0:
            row(v, sorted(through(*divmod(j, q))))
    if bits:
        out.append(63+(buf << (6-bits))+(1 << (6-bits))-1)
    return out


def images(line, full, alpha, r, s):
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
        if full[h] >= 0:
            yield full[inf_image[h*k]//k]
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
    n, line, mate, full = build()
    out = sys.stdout.buffer
    out.write(sparse(n, line, mate, full))
    out.write(b"\n")
    for params in [(1, 0, 1), (3, 0, 0)]:
        out.write(" ".join(map(str, images(line, full, *params))).encode("ascii"))
        out.write(b"\n")


if __name__ == "__main__":
    main()
