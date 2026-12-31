"""Generate a 12-regular graph of girth ten on 339537 vertices.

Start with the Hermitian chart of the split Cayley hexagon of order 11
used in our earlier graphs. We found new perfect matchings for the
ordinary lines and lines at infinity by forbidding short transitions.
In the exceptional chart a tree on the 12 directions determines 11 hubs.
Each hub receives 12 leaves from its two directions. Central translation
acts as a graph automorphism of order 11.

Elements of F_121 are encoded by x + 11*y for x + i*y, i^2 = 2.
A point is (a,b,c,d) with a in F_11, b,c,d in F_121, up to F_11 scaling,
satisfying Tr(b*conj(d)) + Norm(c) = 2*a^2.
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
    (2, (0, 8, 1, 4, 2, 5, 3, 6, 7, 11, 9, 10)),
    (5, (0, 2, 1, 4, 3, 5, 6, 11, 7, 9, 8, 10)),
    (3, (0, 4, 1, 9, 2, 5, 3, 8, 6, 11, 7, 10)),
    (6, (0, 3, 1, 10, 2, 4, 5, 11, 6, 8, 7, 9)),
    (2, (0, 4, 1, 2, 3, 8, 5, 11, 6, 9, 7, 10)),
    (9, (0, 6, 1, 3, 2, 4, 5, 8, 7, 10, 9, 11)),
    (6, (0, 1, 2, 7, 3, 10, 4, 11, 5, 8, 6, 9)),
    (2, (0, 11, 1, 3, 2, 7, 4, 5, 6, 10, 8, 9)),
    (9, (0, 10, 1, 5, 2, 3, 4, 11, 6, 7, 8, 9)),
    (1, (0, 5, 1, 8, 2, 3, 4, 9, 6, 10, 7, 11)),
    (10, (0, 7, 1, 5, 2, 11, 3, 6, 4, 9, 8, 10)),
    (10, (0, 8, 1, 3, 2, 4, 5, 10, 6, 9, 7, 11)),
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


AT_INFINITY = (0, 10, 1, 3, 2, 4, 5, 7, 6, 9, 8, 11)

# Two (direction, first intercept, positions) triples per hub.
HUBS = [
    ((7, 0, (0, 10, 9, 8, 7, 6, 5, 4, 3)), (0, 0, (0, 9, 7))),
    ((7, 9, (7, 9)), (5, 0, (0, 4, 8, 1, 5, 9, 2, 6, 10, 3))),
    ((5, 10, (8,)), (2, 0, (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10))),
    ((11, 0, (0, 8, 5, 2)), (0, 3, (1, 5, 9, 2, 6, 10, 3, 7))),
    ((11, 4, (5, 9, 2, 6, 10, 3, 7)), (3, 0, (0, 9, 7, 5, 3))),
    ((3, 5, (7, 4, 1, 9, 6, 3)), (1, 0, (0, 7, 3, 10, 6, 2))),
    ((6, 0, (0, 9, 7, 5, 3, 1, 10, 8, 6)), (1, 6, (3, 9, 4))),
    ((6, 9, (3, 7)), (4, 0, (0, 4, 8, 1, 5, 9, 2, 6, 10, 3))),
    ((8, 0, (0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1)), (4, 10, (0,))),
    ((9, 0, (0, 8, 5, 2, 10, 7, 4, 1, 9, 6, 3)), (1, 9, (3,))),
    ((10, 0, (0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1)), (1, 10, (10,))),
]


def original():
    # The H lines entirely at infinity each contain k scalar directions.
    remaining = L+H
    line = [-1]*(INF*q)
    mate = [-1]*L
    for v in range(INF):
        h, e = divmod(v, k)
        target, pairs = TABLE[e]
        slope = M[h//q][I[KAPPA]] % q if h != H-1 else 0
        for a in range(q):
            if a*slope % q != target:
                line[v*q+a] = remaining
                remaining += 1
                continue
            pts = through(v, a)
            lifted = [pts[a*t % q if t < q else q] for t in pairs]
            for x, y in zip(lifted[::2], lifted[1::2]):
                assert mate[x] == mate[y] == -1
                mate[x], mate[y] = y, x
    assert remaining == 339792
    return remaining, line, mate


def build():
    n, line, mate = original()
    root = (H-1)*k
    removed = {root+q, L+H-1}
    extra = []

    for h in range(H-1):
        if M[h//q][I[KAPPA]] % q == 0:
            removed.add(L+h)
            for i, j in zip(AT_INFINITY[::2], AT_INFINITY[1::2]):
                extra.append((h*k+i, h*k+j))

    # One hub port per exceptional line. Match the remaining ten
    # positions of the line in pairs, using increasing position order.
    for j, row in enumerate(HUBS):
        for e, start, positions in row:
            v = root+e
            for a, t in enumerate(positions, start):
                assert line[v*q+a] not in removed
                removed.add(line[v*q+a])
                pts = through(v, a)[:q]
                extra.append((root+j, pts.pop(t)))
                extra.extend(zip(pts[::2], pts[1::2]))

    index = []
    count = 0
    for v in range(n):
        if v in removed:
            index.append(-1)
        else:
            index.append(count)
            count += 1
    assert count == 339537 and len(removed) == 255
    extra.extend((a, b) for a, b in enumerate(mate) if 0 <= b < a)
    short = [(min(index[a], index[b]), max(index[a], index[b])) for a, b in extra]
    assert all(0 <= a < b < L-1 for a, b in short)
    short.sort(key=lambda ab: (ab[1], ab[0]))
    return count, line, short, index


def sparse(n, line, short, index):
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

    for a, b in short:
        row(b, (a,))
    for h in range(H):
        v = index[L+h]
        if v >= 0:
            assert h < H-1
            row(v, range(h*k, (h+1)*k))
    for j, x in enumerate(line):
        if x >= 0 and index[x] >= 0:
            row(index[x], sorted(index[u] for u in through(*divmod(j, q))))
    if bits:
        out.append(63+(buf << (6-bits))+(1 << (6-bits))-1)
    return out


def shear(line, index):
    def next_h(h):
        return h if h == H-1 else h-h%q+(h+1)%q

    def next_infinity(w):
        h, e = divmod(w, k)
        return k*next_h(h)+e

    for v in range(INF-1):
        yield next_infinity(v)
    for v in range(INF, AT_ZERO, q):
        for t in range(q):
            yield v-1+(t+1)%q
    yield from range(AT_ZERO-1, L-1)
    for h in range(H):
        if index[L+h] >= 0:
            yield index[L+next_h(h)]
    for j, v in enumerate(line):
        if v >= 0 and index[v] >= 0:
            w, a = divmod(j, q)
            yield index[line[next_infinity(w)*q+a]]


def main():
    n, line, short, index = build()
    out = sys.stdout.buffer
    out.write(sparse(n, line, short, index))
    out.write(b"\n")
    out.write(" ".join(map(str, shear(line, index))).encode("ascii"))
    out.write(b"\n")


if __name__ == "__main__":
    main()
