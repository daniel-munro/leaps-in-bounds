"""A 14-regular graph of girth 10 on 782368 vertices in sparse6.

Start from the Hermitian chart of the split Cayley hexagon H(13) of order 13
(girth 12, 804468 vertices). Elements x + i*y of F_169 (with i^2 = 2) are
represented as pairs (x, y), with KAPPA = (0, 5) of norm 2.

Stage 1 (single-direction pencil deletion): through each of the 2197 affine
points at infinity in direction e = 0, delete 10 finite lines (intercepts a in
TABLE) and replace each by a perfect matching avoiding all lifted 8- and
9-cycles (-21970 vertices, to 782498).

Stage 2 (generalized arbitrary-matching pole spokes): at h = H - 1 (b = 0),
keep the central line and delete all 13 non-central lines through each of 10
pole points v_e (e in POLE_MATCH), replacing each by a transversal-shifted
perfect matching POLE_MATCH[e] along S_e = -conj(r0)*Z[e] with r0 = (1, 0),
saving 10 * 13 = 130 further vertices (782498 -> 782368).

Two Heisenberg translations (1, (1, 0), 0) and (1, (0, 0), 1) generate a group
of order 13^2 = 169 of automorphisms, printed after the sparse6 line.

Based on the Hermitian chart and vectorized sparse6 writer from
daniel-munro/leaps-in-bounds (PR #1124, PR #1146, PR #1156).
"""
import sys
import numpy as np

q = 13
NU = 2
KAPPA = (0, 5)
TABLE = [
    (),
    (9, 10, 0, 3, 8, 12, 5, 7, 2, 4, 6, 11, 1, 13),
    (5, 10, 6, 11, 3, 7, 8, 12, 0, 9, 2, 4, 1, 13),
    (4, 5, 11, 12, 8, 9, 2, 7, 6, 10, 0, 3, 1, 13),
    (3, 4, 2, 12, 0, 10, 6, 11, 5, 7, 8, 9, 1, 13),
    (2, 7, 6, 10, 9, 11, 4, 5, 0, 3, 8, 12, 1, 13),
    (9, 11, 2, 12, 4, 5, 6, 8, 0, 10, 3, 7, 1, 13),
    (8, 12, 0, 3, 2, 7, 4, 5, 9, 11, 6, 10, 1, 13),
    (),
    (6, 10, 0, 9, 2, 12, 3, 8, 4, 11, 5, 7, 1, 13),
    (),
    (2, 12, 6, 8, 4, 5, 9, 11, 0, 10, 3, 7, 1, 13),
    (3, 4, 10, 11, 2, 12, 8, 9, 0, 6, 5, 7, 1, 13),
]
R0 = (1, 0)
POLE_MATCH = {
    0: (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12),
    2: (1, 4, 2, 5, 3, 6, 7, 10, 8, 11, 9, 12),
    3: (1, 10, 2, 6, 3, 9, 4, 8, 5, 12, 7, 11),
    5: (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12),
    7: (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12),
    8: (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12),
    9: (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12),
    10: (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12),
    11: (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12),
    12: (1, 9, 2, 7, 3, 8, 4, 12, 5, 10, 6, 11),
}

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
    spokes = np.array([ee in POLE_MATCH for ee in range(k)], dtype=bool)
    gone = ((e == 0) & (h < H - 1) & active[a]) | ((h == H - 1) & spokes[e])

    mate_lo = np.full(L, -1, np.int64)
    # Stage 1 matchings
    for aa in range(1, q):
        pairs = TABLE[aa]
        if not pairs:
            continue
        sel = np.flatnonzero((e == 0) & (h < H - 1) & (a == aa))
        for x, y in zip(pairs[::2], pairs[1::2]):
            px = ln[sel, q] if x == q else ln[sel, (aa * x) % q]
            py = ln[sel, q] if y == q else ln[sel, (aa * y) % q]
            lo = np.minimum(px, py)
            hi = np.maximum(px, py)
            assert (mate_lo[hi] < 0).all()
            mate_lo[hi] = lo

    # Stage 2 generalized pole-spoke matchings at h = H - 1
    neg_conj_r0 = neg(conj(R0))
    for ee, pairs in POLE_MATCH.items():
        v_pole = (H - 1) * k + ee
        s_vec = mul(neg_conj_r0, Z[ee])
        base = AZ + ee * Q
        for t in range(q):
            center = mul((t, 0), s_vec)
            c_pt = base + code(center)
            assert mate_lo[c_pt] < 0
            mate_lo[c_pt] = v_pole
            for u, w in zip(pairs[::2], pairs[1::2]):
                px = base + code(add(center, mul((u, 0), DIR[ee])))
                py = base + code(add(center, mul((w, 0), DIR[ee])))
                lo, hi = (px, py) if px < py else (py, px)
                assert mate_lo[hi] < 0
                mate_lo[hi] = lo

    ln = np.concatenate([ln, np.arange(INF, dtype=np.int32).reshape(H, k)])
    gone = np.concatenate([gone, np.zeros(H, bool)])
    kept = np.flatnonzero(~gone)
    n = L + len(kept)
    assert n == 782368, f"Expected 782368, got {n}"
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

    for alpha, r, s in [(1, R0, 0), (1, (0, 0), 1)]:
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
