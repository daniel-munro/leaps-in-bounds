"""A 12-regular graph of girth 10 on 339561 vertices.

This refines our previous 339792-vertex construction (PR #1124).
Both use the Hermitian chart of the split Cayley hexagon of order 11.
The first stage removes 14520 disjoint lines. The second stage also
removes 121 lines at infinity and 110 lines in the b=0 chart. Each
deleted line is replaced by a perfect matching of its incident points.
At the second stage the lines in each of ten families share a point.
Their matchings were selected by a search on the residual graph.
The permutation is induced by the shear d -> d + i*b.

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


# Perfect matching of the twelve directions on the selected lines at infinity.
AT_INFINITY = (0, 8, 1, 2, 3, 7, 4, 5, 6, 10, 9, 11)

# On b=0, one row per intercept. Consecutive entries are matched.
# Position 11 is the point shared by all eleven deleted lines in a family.
ZERO_TABLE = {
    0: (
        (11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
        (11, 4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10),
        (11, 8, 0, 2, 4, 6, 10, 1, 3, 5, 7, 9),
        (11, 1, 0, 3, 6, 9, 4, 7, 10, 2, 5, 8),
        (11, 5, 0, 4, 8, 1, 9, 2, 6, 10, 3, 7),
        (11, 9, 0, 5, 10, 4, 3, 8, 2, 7, 1, 6),
        (11, 2, 0, 6, 1, 7, 8, 3, 9, 4, 10, 5),
        (11, 6, 0, 7, 3, 10, 2, 9, 5, 1, 8, 4),
        (11, 10, 0, 8, 5, 2, 7, 4, 1, 9, 6, 3),
        (11, 3, 0, 9, 7, 5, 1, 10, 8, 6, 4, 2),
        (11, 7, 0, 10, 9, 8, 6, 5, 4, 3, 2, 1),
    ),
    1: (
        (11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
        (11, 2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10),
        (11, 4, 0, 2, 6, 8, 10, 1, 3, 5, 7, 9),
        (11, 6, 0, 3, 9, 1, 4, 7, 10, 2, 5, 8),
        (11, 8, 0, 4, 1, 5, 9, 2, 6, 10, 3, 7),
        (11, 10, 0, 5, 4, 9, 3, 8, 2, 7, 1, 6),
        (11, 1, 0, 6, 7, 2, 8, 3, 9, 4, 10, 5),
        (11, 3, 0, 7, 10, 6, 2, 9, 5, 1, 8, 4),
        (11, 5, 0, 8, 2, 10, 7, 4, 1, 9, 6, 3),
        (11, 7, 0, 9, 5, 3, 1, 10, 8, 6, 4, 2),
        (11, 9, 0, 10, 8, 7, 6, 5, 4, 3, 2, 1),
    ),
    2: (
        (11, 5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
        (11, 7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
        (11, 9, 0, 2, 4, 6, 8, 10, 1, 3, 5, 7),
        (11, 0, 3, 6, 9, 1, 4, 7, 10, 2, 5, 8),
        (11, 2, 0, 4, 8, 1, 5, 9, 6, 10, 3, 7),
        (11, 4, 0, 5, 10, 9, 3, 8, 2, 7, 1, 6),
        (11, 6, 0, 1, 7, 2, 8, 3, 9, 4, 10, 5),
        (11, 8, 0, 7, 3, 10, 6, 2, 9, 5, 1, 4),
        (11, 10, 0, 8, 5, 2, 7, 4, 1, 9, 6, 3),
        (11, 1, 0, 9, 7, 5, 3, 10, 8, 6, 4, 2),
        (11, 3, 0, 10, 9, 8, 7, 6, 5, 4, 2, 1),
    ),
    3: (
        (11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
        (11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
        (11, 1, 0, 2, 4, 6, 8, 10, 3, 5, 7, 9),
        (11, 2, 0, 3, 6, 9, 1, 4, 7, 10, 5, 8),
        (11, 3, 0, 4, 8, 1, 5, 9, 2, 6, 10, 7),
        (11, 4, 0, 5, 10, 9, 3, 8, 2, 7, 1, 6),
        (11, 5, 0, 6, 1, 7, 2, 8, 3, 9, 4, 10),
        (11, 6, 0, 7, 3, 10, 2, 9, 5, 1, 8, 4),
        (11, 7, 0, 8, 5, 2, 10, 4, 1, 9, 6, 3),
        (11, 8, 0, 9, 7, 5, 3, 1, 10, 6, 4, 2),
        (11, 9, 0, 10, 8, 7, 6, 5, 4, 3, 2, 1),
    ),
    4: (
        (11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
        (11, 7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
        (11, 3, 0, 2, 4, 6, 8, 10, 1, 5, 7, 9),
        (11, 10, 0, 3, 6, 9, 1, 4, 7, 2, 5, 8),
        (11, 6, 0, 4, 8, 1, 5, 9, 2, 10, 3, 7),
        (11, 2, 0, 5, 10, 4, 9, 3, 8, 7, 1, 6),
        (11, 9, 0, 6, 1, 7, 2, 8, 3, 4, 10, 5),
        (11, 5, 0, 7, 3, 10, 6, 2, 9, 1, 8, 4),
        (11, 1, 0, 8, 5, 2, 10, 7, 4, 9, 6, 3),
        (11, 8, 0, 9, 7, 5, 3, 1, 10, 6, 4, 2),
        (11, 4, 0, 10, 9, 8, 7, 6, 5, 3, 2, 1),
    ),
    5: (
        (11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
        (11, 7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10),
        (11, 2, 0, 4, 6, 8, 10, 1, 3, 5, 7, 9),
        (11, 8, 0, 3, 6, 9, 1, 4, 7, 10, 2, 5),
        (11, 3, 0, 4, 8, 1, 5, 9, 2, 6, 10, 7),
        (11, 9, 0, 5, 10, 4, 3, 8, 2, 7, 1, 6),
        (11, 4, 0, 6, 1, 7, 2, 8, 3, 9, 10, 5),
        (11, 10, 0, 7, 3, 6, 2, 9, 5, 1, 8, 4),
        (11, 5, 0, 8, 2, 10, 7, 4, 1, 9, 6, 3),
        (11, 0, 9, 7, 5, 3, 1, 10, 8, 6, 4, 2),
        (11, 6, 0, 10, 9, 8, 7, 5, 4, 3, 2, 1),
    ),
    7: (
        (11, 5, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10),
        (11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
        (11, 4, 0, 2, 6, 8, 10, 1, 3, 5, 7, 9),
        (11, 9, 0, 3, 6, 1, 4, 7, 10, 2, 5, 8),
        (11, 3, 0, 4, 8, 1, 5, 9, 2, 6, 10, 7),
        (11, 8, 0, 5, 10, 4, 9, 3, 2, 7, 1, 6),
        (11, 2, 0, 6, 1, 7, 8, 3, 9, 4, 10, 5),
        (11, 7, 0, 3, 10, 6, 2, 9, 5, 1, 8, 4),
        (11, 1, 0, 8, 5, 2, 10, 7, 4, 9, 6, 3),
        (11, 6, 0, 9, 7, 5, 3, 1, 10, 8, 4, 2),
        (11, 0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1),
    ),
    8: (
        (11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
        (11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
        (11, 8, 0, 2, 4, 6, 10, 1, 3, 5, 7, 9),
        (11, 6, 0, 3, 9, 1, 4, 7, 10, 2, 5, 8),
        (11, 4, 0, 8, 1, 5, 9, 2, 6, 10, 3, 7),
        (11, 2, 0, 5, 10, 4, 9, 3, 8, 7, 1, 6),
        (11, 0, 6, 1, 7, 2, 8, 3, 9, 4, 10, 5),
        (11, 9, 0, 7, 3, 10, 6, 2, 5, 1, 8, 4),
        (11, 7, 0, 8, 5, 2, 10, 4, 1, 9, 6, 3),
        (11, 5, 0, 9, 7, 3, 1, 10, 8, 6, 4, 2),
        (11, 3, 0, 10, 9, 8, 7, 6, 5, 4, 2, 1),
    ),
    9: (
        (11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
        (11, 6, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10),
        (11, 1, 0, 2, 4, 6, 8, 10, 3, 5, 7, 9),
        (11, 7, 0, 3, 6, 9, 1, 4, 10, 2, 5, 8),
        (11, 2, 0, 4, 8, 1, 5, 9, 6, 10, 3, 7),
        (11, 8, 0, 5, 10, 4, 9, 3, 2, 7, 1, 6),
        (11, 3, 0, 6, 1, 7, 2, 8, 9, 4, 10, 5),
        (11, 9, 0, 7, 3, 10, 6, 2, 5, 1, 8, 4),
        (11, 4, 0, 8, 5, 2, 10, 7, 1, 9, 6, 3),
        (11, 10, 0, 9, 7, 5, 3, 1, 8, 6, 4, 2),
        (11, 5, 0, 10, 9, 8, 7, 6, 4, 3, 2, 1),
    ),
    10: (
        (11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10),
        (11, 3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10),
        (11, 5, 0, 2, 4, 6, 8, 10, 1, 3, 7, 9),
        (11, 7, 0, 3, 6, 9, 1, 4, 10, 2, 5, 8),
        (11, 9, 0, 4, 8, 1, 5, 2, 6, 10, 3, 7),
        (11, 0, 5, 10, 4, 9, 3, 8, 2, 7, 1, 6),
        (11, 2, 0, 6, 1, 7, 8, 3, 9, 4, 10, 5),
        (11, 4, 0, 7, 3, 10, 6, 2, 9, 5, 1, 8),
        (11, 6, 0, 8, 5, 2, 10, 7, 4, 1, 9, 3),
        (11, 8, 0, 9, 7, 5, 3, 1, 10, 6, 4, 2),
        (11, 10, 0, 9, 8, 7, 6, 5, 4, 3, 2, 1),
    ),
}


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
    removed = set()
    extra = []

    def replace(v, points, positions):
        assert v >= L and v not in removed
        removed.add(v)
        for i, j in zip(positions[::2], positions[1::2]):
            a, b = points[i], points[j]
            assert mate[a] == mate[b] == -1
            extra.append((min(a, b), max(a, b)))

    for h in range(H-1):
        if M[h//q][I[KAPPA]] % q == 0:
            replace(L+h, range(h*k, h*k+k), AT_INFINITY)
    for e, rows in ZERO_TABLE.items():
        v = (H-1)*k+e
        for a, positions in enumerate(rows):
            replace(line[v*q+a], through(v, a), positions)

    assert len(removed) == 231 and len(extra) == 1386
    index = list(range(L))
    count = L
    for v in range(L, n):
        if v in removed:
            index.append(-1)
        else:
            index.append(count)
            count += 1
    assert count == 339561
    short = [(a, b) for b, a in enumerate(mate) if 0 <= a < b]
    short.extend(extra)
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
            row(v, range(h*k, (h+1)*k))
    for j, x in enumerate(line):
        if x >= 0 and index[x] >= 0:
            row(index[x], sorted(through(*divmod(j, q))))
    if bits:
        out.append(63+(buf << (6-bits))+(1 << (6-bits))-1)
    return out


def shear(line, index):
    def next_h(h):
        return h if h == H-1 else h-h%q+(h+1)%q

    def next_infinity(w):
        h, e = divmod(w, k)
        return k*next_h(h)+e

    for v in range(INF):
        yield next_infinity(v)
    for v in range(INF, AT_ZERO, q):
        for t in range(q):
            yield v+(t+1)%q
    yield from range(AT_ZERO, L)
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
