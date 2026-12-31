"""A 20-regular graph of girth 10 on 5138153 vertices in sparse6.

Start from the Hermitian chart of the split Cayley hexagon H(19) of order 19
(girth 12, 5227320 vertices). Elements x + i*y of F_361 (with i^2 = 2) are
represented as pairs (x, y). Through each of the 6859 affine points at infinity
in direction e = 0, we delete 12 finite lines (TABLE) plus the line at infinity (INF_LINE) and replace each deleted line by a
perfect matching on its 20 incident points. Lines through the same point at
infinity share that point; the matchings avoid all 8-cycles and 9-cycles lifted
to hexagons of H(19).

Two Heisenberg translations generate a group of order 6859 of automorphisms,
printed after the sparse6 line.

Based on the Hermitian chart and vectorized sparse6 writer from
daniel-munro/leaps-in-bounds (PR #1124, PR #1146, PR #1156).
"""
import sys
import numpy as np

q = 19
NU = 2
KAPPA = (2, 1)
TABLE = [
    (),
    (0, 13, 8, 16, 5, 10, 15, 18, 2, 3, 6, 9, 4, 7, 14, 17, 11, 12, 1, 19),
    (0, 13, 11, 16, 10, 12, 5, 9, 2, 6, 8, 14, 17, 18, 3, 15, 4, 7, 1, 19),
    (14, 17, 4, 13, 5, 8, 9, 16, 6, 10, 2, 3, 15, 18, 11, 12, 0, 7, 1, 19),
    (2, 3, 14, 17, 5, 10, 9, 16, 4, 7, 11, 12, 6, 8, 15, 18, 0, 13, 1, 19),
    (13, 17, 10, 12, 5, 9, 4, 18, 2, 6, 0, 7, 11, 16, 8, 14, 3, 15, 1, 19),
    (5, 9, 11, 16, 10, 12, 17, 18, 2, 6, 3, 15, 0, 7, 4, 13, 8, 14, 1, 19),
    (13, 17, 4, 16, 2, 18, 11, 14, 5, 8, 0, 3, 7, 9, 6, 10, 12, 15, 1, 19),
    (5, 9, 2, 6, 3, 15, 8, 14, 4, 13, 10, 12, 17, 18, 0, 7, 11, 16, 1, 19),
    (5, 9, 2, 6, 17, 18, 11, 16, 3, 15, 0, 13, 8, 14, 10, 12, 4, 7, 1, 19),
    (3, 15, 8, 14, 2, 6, 0, 13, 11, 16, 5, 9, 10, 12, 17, 18, 4, 7, 1, 19),
    (11, 12, 2, 3, 15, 18, 14, 17, 4, 13, 0, 7, 5, 10, 8, 16, 6, 9, 1, 19),
    (7, 9, 2, 18, 6, 8, 11, 14, 5, 10, 4, 16, 13, 17, 12, 15, 0, 3, 1, 19),
    (),
    (),
    (),
    (),
    (),
    (),
]
INF_LINE = (3, 9, 8, 14, 13, 17, 10, 16, 5, 11, 6, 7, 2, 4, 1, 15, 12, 18, 0, 19)

k, Q, H = q + 1, q * q, q ** 3 + 1
INF = H * k
L = H * (Q + q + 1)
AZ = INF + (Q - 1) * Q * q
HALF = (q + 1) // 2
INV = [0] + [pow(x, q - 2, q) for x in range(1, q)]
INVA = np.array(INV, dtype=np.int64)


def mul(a, b):
    return (a[0] * b[0] + NU * a[1] * b[1]) % q, (a[0] * b[1] + a[1] * b[0]) % q


def add(a, b):
    return (a[0] + b[0]) % q, (a[1] + b[1]) % q


def neg(a):
    return -a[0] % q, -a[1] % q


def conj(a):
    return a[0], -a[1] % q


def norm(a):
    return (a[0] * a[0] - NU * a[1] * a[1]) % q


def inverse(a):
    m = INVA[norm(a)]
    return a[0] * m % q, -a[1] * m % q


def code(a):
    return a[0] + q * a[1]


def dec(x):
    return x % q, x // q


DIR = [(1, j) for j in range(q)] + [(0, 1)]
Z = [mul(KAPPA, mul(conj(b), inverse(b))) for b in DIR]
ZC = np.array([code(z) for z in Z], dtype=np.int64)
WHICH = np.full(Q, -1, dtype=np.int64)
WHICH[ZC] = np.arange(k)


def name(b, c, d):
    cb, cc, cd = code(b), code(c), code(d)
    far = INF + ((cb - 1) * Q + cc) * q + mul(d, inverse(b))[1]
    return np.where(cb > 0, far, AZ + WHICH[cc] * Q + cd)


def lines():
    out = np.empty((INF * q, k), np.int32)
    h = np.arange(H - 1)
    z, r = dec(h // q), h % q
    w = (-HALF * norm(z)) % q, r
    for e in range(k):
        f = mul(Z[e], conj(z))
        for a in range(q):
            row = (h * k + e) * q + a
            last = ((H - 1) * k + e) * q + a
            for t in range(q):
                b = (a, t) if e == q else (t, (a + e * t) % q)
                c = add(mul(b, z), neg(Z[e]))
                out[row, t] = name((np.full(H - 1, b[0]), np.full(H - 1, b[1])), c, add(mul(b, w), f))
                out[last, t] = AZ + e * Q + code(b)
            out[row, q] = h * k + e
            out[last, q] = (H - 1) * k + e
    return out


def point_map(alpha, r, s):
    img = np.empty(L, np.int64)
    ai = INV[alpha]
    a2 = ai * ai % q
    h = np.arange(H - 1)
    z, t = dec(h // q), h % q
    zz = add(z, r)
    zz = zz[0] * ai % q, zz[1] * ai % q
    hh = code(zz) * q + (t + s - mul(conj(r), z)[1]) * a2 % q
    hh = np.append(hh, H - 1)
    for e in range(k):
        img[np.arange(H) * k + e] = hh * k + e
    x = np.arange(AZ - INF)
    b, c, t = dec(x // (Q * q) + 1), dec(x // q % Q), x % q
    d = mul(b, ((2 - norm(c)) * HALF * INVA[norm(b)] % q, t))
    x = np.arange(L - AZ)
    c0 = dec(ZC[x // Q])
    zero = np.zeros(L - AZ, np.int64)
    b = np.concatenate([b[0], zero]), np.concatenate([b[1], zero])
    c = np.concatenate([c[0], c0[0]]), np.concatenate([c[1], c0[1]])
    d1 = dec(x % Q)
    d = np.concatenate([d[0], d1[0]]), np.concatenate([d[1], d1[1]])
    m = (-HALF * norm(r)) % q, s
    dd = add(add(d, neg(mul(conj(r), c))), mul(m, b))
    img[INF:] = name((alpha * b[0] % q, alpha * b[1] % q), add(c, mul(r, b)), (dd[0] * ai % q, dd[1] * ai % q))
    return img


def write_sparse6(n, blocks, out):
    w = (n - 1).bit_length()
    head = [58, 126] + ([] if n < 258048 else [126])
    head += [63 + ((n >> s) & 63) for s in ((12, 6, 0) if n < 258048 else (30, 24, 18, 12, 6, 0))]
    out.write(bytes(head))
    carry = np.zeros(0, np.uint8)
    prev = 0
    shifts = np.arange(w, -1, -1)
    val = np.array([32, 16, 8, 4, 2, 1], np.uint8)
    for v0, nb0 in blocks:
        for i in range(0, len(v0), 1 << 16):
            v, nb = v0[i:i + (1 << 16)], nb0[i:i + (1 << 16)].astype(np.int64)
            before = np.concatenate([[prev], v[:-1]])
            jump = v > before + 1
            rec = np.full((len(v), nb.shape[1] + 1), -1, np.int64)
            rec[jump, 0] = (1 << w) | v[jump]
            rec[:, 1:] = nb
            rec[~jump & (v > before), 1] |= 1 << w
            prev = int(v[-1])
            rec = rec[rec >= 0]
            bits = np.concatenate([carry, ((rec[:, None] >> shifts) & 1).astype(np.uint8).ravel()])
            m = len(bits) // 6 * 6
            out.write(((bits[:m].reshape(-1, 6) * val).sum(1) + 63).astype(np.uint8).tobytes())
            carry = bits[m:]
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), np.uint8)])
        out.write(bytes([63 + int((bits * val).sum())]))
    out.write(b"\n")


def main():
    ln = lines()
    row = np.arange(len(ln))
    h, e, a = row // q // k, row // q % k, row % q
    active = np.array([bool(t) for t in TABLE], dtype=bool)
    gone = (e == 0) & (h < H - 1) & active[a]
    mate_lo = np.full(L, -1, np.int64)
    for aa in range(1, q):
        pairs = TABLE[aa]
        if not pairs:
            continue
        sel = np.flatnonzero(gone & (a == aa))
        for x, y in zip(pairs[::2], pairs[1::2]):
            px = ln[sel, q] if x == q else ln[sel, (aa * x) % q]
            py = ln[sel, q] if y == q else ln[sel, (aa * y) % q]
            lo = np.minimum(px, py)
            hi = np.maximum(px, py)
            assert (mate_lo[hi] < 0).all()
            mate_lo[hi] = lo

    gone_inf = np.zeros(H, bool)
    if INF_LINE:
        gone_inf[:H - 1] = True
        hs = np.arange(H - 1, dtype=np.int64)
        for x, y in zip(INF_LINE[::2], INF_LINE[1::2]):
            ix = 0 if x == q else x + 1
            iy = 0 if y == q else y + 1
            px = hs * k + ix
            py = hs * k + iy
            lo = np.minimum(px, py)
            hi = np.maximum(px, py)
            assert (mate_lo[hi] < 0).all()
            mate_lo[hi] = lo

    ln = np.concatenate([ln, np.arange(INF, dtype=np.int32).reshape(H, k)])
    gone = np.concatenate([gone, gone_inf])
    kept = np.flatnonzero(~gone)
    n = L + len(kept)
    assert n == 5138153, f"Expected 5138153, got {n}"
    number = np.full(len(ln), -1, np.int64)
    number[kept] = L + np.arange(len(kept))
    out = sys.stdout.buffer
    v = np.flatnonzero(mate_lo >= 0)

    def blocks():
        yield v, mate_lo[v][:, None]
        for i in range(0, len(kept), 1 << 18):
            s = kept[i:i + (1 << 18)]
            yield number[s], np.sort(ln[s], 1)

    write_sparse6(n, blocks(), out)

    at = np.full((L - INF, k), -1, np.int32)
    for t in range(q):
        ok = ln[:INF * q, t] < AZ
        at[ln[:INF * q][ok, t] - INF, e[ok]] = row[ok]
    top = row[h == H - 1]
    for t in range(q):
        at[ln[top, t] - INF] = top[:, None]
    assert (at >= 0).all()
    fin = kept[kept < INF * q]
    ref = np.where((h < H - 1) & (ln[:INF * q, 0] >= AZ), ln[:INF * q, 1], ln[:INF * q, 0])[fin]

    for alpha, r, s in [(1, (1, 0), 0), (1, (0, 1), 0)]:
        img = point_map(alpha, r, s)
        limg = number[np.concatenate([at[img[ref] - INF, img[ln[fin, q]] % k],
                                      INF * q + img[ln[kept[len(fin):], 0]] // k])]
        assert (limg >= 0).all()
        full = np.concatenate([img, limg])
        for i in range(0, n, 1 << 19):
            out.write((b" " if i else b"") + " ".join(map(str, full[i:i + (1 << 19)].tolist())).encode())
        out.write(b"\n")


if __name__ == "__main__":
    main()
