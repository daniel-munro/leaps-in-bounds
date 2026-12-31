"""Build a 14-regular girth-ten graph on 782341 vertices in sparse6.

The base is a Hermitian chart of the split Cayley hexagon over F_13.
All elements of F_169 are encoded as x + 13*y for x + i*y, i^2 = 2.
An affine point is (1,b,c,d), where Tr(b*conj(d)) + Norm(c) = 2.
Through each of 2197 ordinary points at infinity of direction zero
we take ten lines out, and pair their ports using TABLE.
We rebuild the exceptional b=0 chart using a pair of linked junctions.
A central translation generates a group of order thirteen.
"""
import sys

q = 13
Q = q*q
k = q+1
H = q**3 + 1
INF = H*k
L = H*(q*q+q+1)
KAPPA = 65  # 5*i
DIR = [1+q*j for j in range(q)] + [q]

# Indexed by intercept a. Finite ports t denote parameter a*t, port 13 is infinity.
TABLE = [
    (),
    (0, 6, 2, 7, 3, 5, 4, 11, 8, 12, 9, 10, 1, 13),
    (0, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11, 12, 1, 13),
    (0, 3, 2, 12, 4, 11, 5, 7, 6, 10, 8, 9, 1, 13),
    (0, 10, 2, 4, 3, 9, 5, 7, 6, 11, 8, 12, 1, 13),
    (0, 4, 2, 12, 3, 5, 6, 10, 7, 11, 8, 9, 1, 13),
    (0, 10, 2, 12, 3, 9, 4, 5, 6, 11, 7, 8, 1, 13),
    (0, 6, 2, 12, 3, 5, 4, 11, 7, 8, 9, 10, 1, 13),
    (),
    (0, 3, 2, 4, 5, 7, 6, 10, 8, 12, 9, 11, 1, 13),
    (),
    (0, 10, 2, 12, 3, 9, 4, 5, 6, 11, 7, 8, 1, 13),
    (0, 3, 2, 4, 5, 7, 6, 11, 8, 12, 9, 10, 1, 13),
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


# The old exceptional points numbered 2 and 4 become two junctions.
A_SIDE = (3, 5, 6, 7, 8, 10, 11, 13)
B_SIDE = (0, 1, 9, 12)
ROOT = (H-1)*k
POINTS = L+2*q


def extra(e, a):
    # The leaves joined to a given hub form an affine transversal.
    r = int(e in A_SIDE)
    v = M[Z[e]][C[DIR[r]]]
    y = M[v][a*I[offset(e, v)] % q]
    start = y//q if e == q else y % q
    step = 5 if e == 1 else 1
    return (q,) + tuple((start+step*i) % q for i in range(q))


def build():
    remaining = POINTS+H-1
    line = [-1]*(INF*q)
    mate = [[] for _ in range(POINTS)]

    def join(x, y):
        mate[max(x, y)].append(min(x, y))

    for v in range(ROOT):
        e = v % k
        for a in range(q):
            pairs = TABLE[a] if e == 0 else ()
            if not pairs:
                line[v*q+a] = remaining
                remaining += 1
                continue
            pts = through(v, a)
            lifted = [pts[a*t % q if t < q else q] for t in pairs]
            for x, y in zip(lifted[::2], lifted[1::2]):
                join(x, y)

    join(ROOT+2, ROOT+4)
    for j, (e0, side) in enumerate(((2, A_SIDE), (4, B_SIDE))):
        junction = ROOT+e0
        for e in side:
            join(junction, ROOT+e)
            for a in range(q):
                pts = through(ROOT+e, a)
                row = [pts[t] for t in extra(e, a)]
                for x, y in zip(row[::2], row[1::2]):
                    join(x, y)

        # Thirteen extra hubs for each of the two remaining directions.
        # Fill the junction's degree, then connect the surplus hubs in pairs.
        start = L+j*q
        for a in range(q):
            for x in through(ROOT+e0, a)[:q]:
                join(start+a, x)
            if a < q-len(side):
                join(junction, start+a)
            elif (q-a) % 2 == 0:
                join(start+a, start+a+1)

    assert remaining == 782341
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

    for v, adj in enumerate(mate):
        if adj:
            row(v, sorted(adj))
    for h in range(H-1):
        row(POINTS+h, range(h*k, (h+1)*k))
    for j, v in enumerate(line):
        if v >= 0:
            row(v, sorted(through(*divmod(j, q))))
    if bits:
        out.append(63+(buf << (6-bits))+(1 << (6-bits))-1)
    return out


def images(line):
    # Translation Im(d/b) -> Im(d/b)+1 fixes the exceptional chart.
    def shift(h):
        return h//q*q+(h+1) % q

    for h in range(H-1):
        for e in range(k):
            yield shift(h)*k+e
    yield from range(ROOT, INF)
    for j in range(INF, AT_ZERO, q):
        for t in range(q):
            yield j+(t+1) % q
    yield from range(AT_ZERO, POINTS)
    for h in range(H-1):
        yield POINTS+shift(h)
    for j, v in enumerate(line):
        if v >= 0:
            h, t = divmod(j, k*q)
            yield line[shift(h)*k*q+t]


def main():
    n, line, mate = build()
    out = sys.stdout.buffer
    out.write(sparse(n, line, mate))
    out.write(b"\n")
    out.write(" ".join(map(str, images(line))).encode("ascii"))
    out.write(b"\n")


if __name__ == "__main__":
    main()
