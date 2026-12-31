"""A 12-regular graph on 339538 vertices.

Adapted by OpenAI Codex for Alark (nbcctwya) from the Hermitian chart
and writer of yangyuwen-bri in Leaps in Bounds PRs 1124 and 1125.
We keep the affine targets of PR 1124, changing their matchings.
We additionally replace 121 horizontal lines at slope zero, the
central line and all 132 noncentral lines at its twelve points.
Each centre connects to a full transversal. On each leaf the
remaining points are paired by reflection about the transversal.
This extends the method of PR 1153 to all twelve pencils.
Elements x+i*y of F_121, with i^2=2, are encoded as x+11*y.
KAPPA=13 (2+i) has norm 2.
"""
import sys

q = 11
Q = q*q
k = q+1
H = q**3 + 1
INF = H*k
L = H*(q*q+q+1)
KAPPA = 13
LAMBDA = 1
DIR = [1+q*j for j in range(q)] + [q]

# A nonzero target and six pairs of normalized positions per orbit.
TABLE = [
    (2, (10, 11, 0, 9, 7, 8, 1, 3, 4, 6, 2, 5)),
    (5, (6, 8, 3, 4, 1, 11, 2, 9, 5, 7, 0, 10)),
    (3, (0, 4, 1, 11, 6, 10, 3, 8, 5, 7, 2, 9)),
    (6, (10, 11, 1, 5, 2, 4, 3, 9, 0, 6, 7, 8)),
    (2, (7, 11, 2, 8, 5, 10, 0, 1, 6, 9, 3, 4)),
    (9, (8, 10, 2, 9, 4, 6, 0, 11, 5, 7, 1, 3)),
    (6, (1, 6, 0, 10, 7, 8, 3, 9, 4, 11, 2, 5)),
    (2, (2, 8, 0, 5, 1, 11, 7, 9, 3, 4, 6, 10)),
    (9, (7, 8, 1, 11, 4, 6, 0, 5, 3, 10, 2, 9)),
    (1, (0, 8, 7, 11, 5, 10, 3, 9, 1, 6, 2, 4)),
    (10, (0, 2, 1, 11, 6, 9, 8, 10, 5, 7, 3, 4)),
    (10, (6, 9, 1, 4, 2, 3, 5, 11, 0, 10, 7, 8)),
]
AT_SLOPE_ZERO = (9, 11, 0, 10, 6, 7, 1, 4, 3, 8, 2, 5)
AT_POLE = (0, 9, 1, 6, 2, 5, 3, 7, 4, 8, 10, 11)
PORT = (4, 6, 1, 2, 0, 3, 9, 5, 10, 5, 2, 8)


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
    assert remaining == 339538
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
    for params in [(1, 0, 1), (2, 0, 0)]:
        out.write(" ".join(map(str, images(line, full, *params))).encode("ascii"))
        out.write(b"\n")


if __name__ == "__main__":
    main()
