"""A 20-regular graph of girth 10 on 5137830 vertices in sparse6.

Refines cage-20-10-upper-5138153.py (PR #1178) by adding 17 shifted-transversal
generalized pole spokes at h = H - 1 (b = 0), removing 17 * 19 = 323 further
vertices (5138153 -> 5137830; -17650 vertices relative to PR #1146).

Start from the Hermitian chart of the split Cayley hexagon H(19) of order 19
(girth 12, 5227320 vertices; i^2 = 2, KAPPA = (2, 1) of norm 2).

Stage 1 (PR #1178): through each of the 6859 affine points at infinity in
direction e = 0, delete 12 finite lines (intercepts a = 1..12, fixed spoke
(1, 19)) plus the affine line at infinity L + h (fixed spoke pairing e = 0
with e = 1), replacing each by a perfect matching avoiding all lifted 8- and
9-cycles (-89167 vertices, to 5138153).

Stage 2 (shifted-transversal pole spokes): at h = H - 1 (b = 0), keep the
central pole line and delete all 19 non-central lines through 17 pole points
v_e (e in POLE_SHIFT). Along each spoke e, transversal centers are shifted
independently to center_t = u_e * DIR[e] + t * S_e (S_e = -conj(r0) * Z[e],
r0 = (1, 12)), with an arbitrary perfect matching on the remaining 18 points.

Two Heisenberg translations (1, (1, 12), 0) and (1, (0, 0), 1) generate an
automorphism group of order 19^2 = 361, printed after the sparse6 line.

Attribution: Hermitian coordinates follow PR #1124/#1125/#1156 (yangyuwen-bri);
the vectorized write_sparse6 function follows cage-14-10-upper-784018.py
(Will Mitchell / StartupBros); neighbour pairings follow Exoo et al.
(arXiv:2511.07247); pole-spoke reduction builds on Junwei Gan (nbcctwya).
"""
import sys
import numpy as np

q = 19
NU = 2
KAPPA = (2, 1)
R0 = (1, 12)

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

# Stage-2 shifted-transversal pole spokes: e -> (shift_u, matching_pairs_on_1..18)
POLE_SHIFT = {
    0: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    1: (1, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    3: (5, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    4: (18, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    5: (6, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    6: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    7: (10, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    8: (7, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    9: (14, (1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 15, 13, 16, 17, 18)),
    12: (0, (1, 2, 3, 4, 5, 12, 6, 7, 8, 15, 9, 16, 10, 13, 11, 18, 14, 17)),
    13: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    14: (1, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    15: (2, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    16: (0, (1, 14, 2, 8, 3, 11, 4, 15, 5, 13, 6, 12, 7, 18, 9, 17, 10, 16)),
    17: (0, (1, 12, 2, 10, 3, 11, 4, 15, 5, 13, 6, 14, 7, 18, 8, 16, 9, 17)),
    18: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
    19: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)),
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
    spokes = np.array([ee in POLE_SHIFT for ee in range(k)], dtype=bool)
    gone = ((e == 0) & (h < H - 1) & active[a]) | ((h == H - 1) & spokes[e])

    mate_lo = np.full(L, -1, np.int64)
    # Stage 1 finite orbit matchings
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

    # Stage 1 affine infinity lines L + h (h < H - 1)
    gone_inf = np.zeros(H, bool)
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

    # Stage 2 shifted-transversal pole spokes at h = H - 1
    neg_conj_r0 = neg(conj(R0))
    for ee, (shift_u, pairs) in POLE_SHIFT.items():
        v_pole = (H - 1) * k + ee
        s_vec = mul(neg_conj_r0, Z[ee])
        base = AZ + ee * Q
        u_vec = mul((shift_u, 0), DIR[ee])
        for t in range(q):
            center = add(u_vec, mul((t, 0), s_vec))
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
    gone = np.concatenate([gone, gone_inf])
    kept = np.flatnonzero(~gone)
    n = L + len(kept)
    assert n == 5137830, f"Expected 5137830, got {n}"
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
