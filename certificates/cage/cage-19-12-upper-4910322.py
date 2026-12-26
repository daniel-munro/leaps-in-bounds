"""Generator witness: Hashimoto's subgraph H_1(q) of the split Cayley hexagon H(q), q = 19: 19-regular of girth 12
on 2(q^5 - 3q^3 - q^2) = 4910322 vertices (K. Hashimoto, 2026, doi:10.5281/zenodo.24858352, Theorem 3.1).

H(q) is built in the trace-free split octonions x = (a, v, w), v = (b,c,d), w = (e,f,g) (Zorn matrices): points are
the 1-spaces with x^2 = 0, lines the 2-spaces on which every product vanishes.  Delete the lines meeting the 4-space
S = {e = 0, f = a}, the points on no other line, the points of the hyperplane a + c + LAM f = 0 and the lines inside
it (LAM = gamma(gamma - 1) with gamma = 2).

Output: sparse6 on the first line, then three automorphisms (collineations of G_2(q) that keep S and the hyperplane,
two unipotent and one diagonal; together a group of order 6498), in the format of the cage checker.
"""
import sys
import numpy as np

Q = 19
LAM = 2
AUTOMORPHISMS = [
    [[1,0,0,13,13,0,0],[12,1,0,1,2,13,0],[0,0,1,18,6,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,13,0,1,0],[12,0,6,15,1,1,1]],
    [[1,0,0,0,0,0,0],[0,1,0,18,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,1,0,1]],
    [[1,0,0,0,0,0,0],[0,2,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,10,0,0,0],[0,0,0,0,10,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,2]],
]

q = Q
Q7 = q**7
INV = np.array([0] + [pow(x, -1, q) for x in range(1, q)], dtype=np.int16)
W = np.array([q**(6 - i) for i in range(7)], dtype=np.int64)


def grid(width):
    idx = np.arange(q**width, dtype=np.int64)
    return [((idx // q**(width - 1 - j)) % q).astype(np.int16) for j in range(width)]
def cols(*c):
    n = max(len(x) for x in c if hasattr(x, "__len__"))
    return np.stack([x if hasattr(x, "__len__") else np.full(n, x, dtype=np.int16) for x in c], axis=1).astype(np.int16)
def points():
    out = []
    b, c, d, e, f = grid(5)
    s = (1 + b.astype(np.int32) * e + c.astype(np.int32) * f) % q
    nz = d != 0
    g = (-s[nz] * INV[d[nz]]) % q
    out.append(cols(1, b[nz], c[nz], d[nz], e[nz], f[nz], g.astype(np.int16)))
    z = np.flatnonzero((d == 0) & (s == 0))
    rep = np.repeat(z, q)
    out.append(cols(1, b[rep], c[rep], d[rep], e[rep], f[rep], np.tile(np.arange(q, dtype=np.int16), len(z))))
    c, d, f, g = grid(4)
    e = (-(c.astype(np.int32) * f + d.astype(np.int32) * g)) % q
    out.append(cols(0, 1, c, d, e.astype(np.int16), f, g))
    d, e, g = grid(3)
    out.append(cols(0, 0, 1, d, e, ((-(d.astype(np.int32) * g)) % q).astype(np.int16), g))
    e, f = grid(2)
    out.append(cols(0, 0, 0, 1, e, f, 0))
    f, g = grid(2)
    out.append(cols(0, 0, 0, 0, 1, f, g))
    (g,) = grid(1)
    out.append(cols(0, 0, 0, 0, 0, 1, g))
    out.append(np.array([[0, 0, 0, 0, 0, 0, 1]], dtype=np.int16))
    P = np.concatenate(out)
    P = P[np.argsort(P.astype(np.int64) @ W, kind="stable")]
    return P

def annihilators(P):
    """for each point x a basis (3 vectors) of {y : xy = 0}"""
    n = len(P)
    B = np.zeros((n, 3, 7), dtype=np.int16)
    for first in range(0, n, 200000):
        x = P[first:first + 200000]
        m = len(x)
        a, b, c, d, e, f, g = x.T
        o = np.zeros(m, dtype=np.int16)
        M = np.stack([np.stack(r, axis=1) for r in (
            (a, o, o, o, b, c, d), (-b, a, o, o, o, g, -f), (-c, o, a, o, -g, o, e), (-d, o, o, a, f, -e, o),
            (e, o, -d, c, -a, o, o), (f, d, o, -b, o, -a, o), (g, -c, b, o, o, o, -a), (a, e, f, g, o, o, o))], axis=1) % q
        rank = np.zeros(m, dtype=np.int64)
        piv = np.zeros((m, 7), dtype=np.int64)
        for col in range(7):
            el = (M[:, :, col] != 0) & (np.arange(8)[None, :] >= rank[:, None])
            idx = np.flatnonzero(el.any(1))
            src = el[idx].argmax(1)
            r = rank[idx]
            tmp = M[idx, src].copy()
            M[idx, src] = M[idx, r]
            row = (tmp * INV[tmp[:, col]][:, None]) % q
            M[idx, r] = row
            fac = M[idx, :, col].copy()
            fac[np.arange(len(idx)), r] = 0
            M[idx] = (M[idx] - fac[:, :, None] * row[:, None, :]) % q
            piv[idx, r] = col
            rank[idx] += 1
        assert (rank == 4).all()
        free = np.ones((m, 7), dtype=bool)
        np.put_along_axis(free, piv[:, :4], False, axis=1)
        fc = np.nonzero(free)[1].reshape(m, 3)
        rows = np.arange(m)
        for i in range(3):
            B[first + rows, i, fc[:, i]] = 1
            for r in range(4):
                B[first + rows, i, piv[:, r]] = (-M[rows, r, fc[:, i]]) % q
    return B

def pivot(v):
    return (v != 0).argmax(1)

def line_codes(x, y):
    """canonical code of the 2-space spanned by the rows of x (normalised) and y"""
    rows = np.arange(len(x))
    px = pivot(x)
    y = (y - y[rows, px][:, None] * x) % q
    py = pivot(y)
    y = (y * INV[y[rows, py]][:, None]) % q
    x2 = (x - x[rows, py][:, None] * y) % q
    cx, cy = x2.astype(np.int64) @ W, y.astype(np.int64) @ W
    return np.where(py < px, cy * Q7 + cx, cx * Q7 + cy)

def build():
    P = points()
    n = len(P)
    assert n == (q**6 - 1) // (q - 1)
    B = annihilators(P)
    # x = sum of x[free_i] B_i: keep the two basis vectors other than one that x really uses
    lead = (B != 0).argmax(2)                       # first nonzero of each basis vector
    coef = np.zeros((n, 3), dtype=np.int16)
    for first in range(0, n, 500000):
        sl = slice(first, first + 500000)
        x, b = P[sl], B[sl]
        # free columns: the columns where exactly this basis vector is 1 and the others are 0
        onehot = [(b[:, i, :] == 1) & (b[:, (i + 1) % 3, :] == 0) & (b[:, (i + 2) % 3, :] == 0) for i in range(3)]
        for i in range(3):
            fc = onehot[i].argmax(1)
            coef[sl, i] = x[np.arange(len(x)), fc]
    check = (coef[:, 0:1] * B[:, 0] + coef[:, 1:2] * B[:, 1] + coef[:, 2:3] * B[:, 2]) % q
    assert np.array_equal(check, P), "x is not in its annihilator"
    i0 = (coef != 0).argmax(1)
    rows = np.arange(n)
    u = B[rows, (i0 + 1) % 3]
    v = B[rows, (i0 + 2) % 3]
    del B, check, coef
    codes = np.empty((n, q + 1), dtype=np.int64)
    for k in range(q + 1):
        y = v if k == q else (u + k * v) % q
        for first in range(0, n, 500000):
            sl = slice(first, first + 500000)
            codes[sl, k] = line_codes(P[sl], y[sl])
    flat = codes.ravel()
    order = np.argsort(flat, kind="stable")
    s = flat[order]
    new = np.ones(len(s), dtype=bool)
    new[1:] = s[1:] != s[:-1]
    LC = s[new]
    assert len(LC) == n and (np.diff(np.flatnonzero(new)) == q + 1).all(), "lines do not have q+1 points each"
    point_line = np.empty(len(s), dtype=np.int64)
    point_line[order] = np.cumsum(new) - 1
    point_line = point_line.reshape(n, q + 1)
    line_point = (order // (q + 1)).reshape(n, q + 1)
    return P, LC, point_line, line_point

def normalize(v):
    rows = np.arange(len(v))
    return (v * INV[v[rows, pivot(v)]][:, None]) % q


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
    P, LC, pl, lp = build()
    codes = P.astype(np.int64) @ W
    a, c, e, f = P[:, 0], P[:, 2], P[:, 4], P[:, 5]
    in_s = (e == 0) & (f == a)
    in_h = (a.astype(np.int32) + c + LAM * f.astype(np.int32)) % q == 0
    lines_s = in_s[lp].any(1)                                   # lines meeting S
    keep_p = ~(lines_s[pl].all(1) | in_h)                       # not: every line meets S, or in the hyperplane
    keep_l = ~(lines_s | in_h[lp].all(1))
    point_id = np.cumsum(keep_p, dtype=np.int64) - 1
    npts = int(keep_p.sum())
    line_id = npts + np.cumsum(keep_l, dtype=np.int64) - 1
    n = npts + int(keep_l.sum())
    edge = keep_p[:, None] & keep_l[pl]
    u = np.broadcast_to(point_id[:, None], pl.shape)[edge]
    v = line_id[pl][edge]
    keys = v * n + u                                            # every point is numbered below every line
    del u, v, edge
    keys.sort()
    out = sys.stdout.buffer
    for piece in sparse6(n, keys):
        out.write(piece)
    out.write(b"\n")
    del keys
    old_p, old_l = np.flatnonzero(keep_p), np.flatnonzero(keep_l)
    for matrix in AUTOMORPHISMS:
        m = np.array(matrix, dtype=np.int32)
        points_to = np.empty(len(P), dtype=np.int64)
        for first in range(0, len(P), 500000):
            part = slice(first, first + 500000)
            image = normalize((P[part].astype(np.int32) @ m.T % q).astype(np.int16))
            points_to[part] = np.searchsorted(codes, image.astype(np.int64) @ W)
        first_point, second_point = points_to[lp[:, 0]], points_to[lp[:, 1]]
        lines_to = np.empty(len(lp), dtype=np.int64)
        for first in range(0, len(lp), 500000):
            part = slice(first, first + 500000)
            lines_to[part] = np.searchsorted(LC, line_codes(P[first_point[part]], P[second_point[part]]))
        image = np.concatenate([point_id[points_to[old_p]], line_id[lines_to[old_l]]])
        out.write(" ".join(map(str, image.tolist())).encode("ascii"))
        out.write(b"\n")
    out.flush()


if __name__ == "__main__":
    main()
