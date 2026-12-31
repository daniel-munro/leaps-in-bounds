"""An 18-regular graph of girth 10 on 2933454 vertices in sparse6.

Refines cage-18-10-upper-2933522.py (Alark / nbcctwya, PR #1125 / #115x) by
replacing the 9 reflection-only pole spokes at h = H - 1 with 13 shifted-
transversal pole spokes (saving 68 further vertices: 2933522 -> 2933454).

Start from the Hermitian chart of the split Cayley hexagon H(17) of order 17
(i^2 = 3, KAPPA = (6, 0) of norm 2, LAMBDA = (1, 0)). Stage 1 deletes the
same 18 nonzero-slope line orbits (TABLE) and 289 slope-zero lines at infinity
(AT_SLOPE_ZERO) as cage-18-10-upper-2933522.py (to 2933675 vertices).

Stage 2 keeps the central pole line at h = H - 1 and deletes all 17 non-central
lines through 13 pole points v_e (e in POLE_SHIFT). Along each spoke e, the
transversal centers are shifted independently by u_e * DIR[e] to
center_t = u_e * DIR[e] + t * S_e (S_e = -conj(r0) * Z[e], r0 = (0, 6)),
with an arbitrary perfect matching on the remaining 16 points per line.
Both Heisenberg translations (1, (0, 6), 0) and (1, (0, 0), 1) remain exact
automorphisms, generating a group of order 17^2 = 289.
"""
import sys
import numpy as np

q = 17
NU = 3
KAPPA = (6, 0)
LAMBDA = (1, 0)
R0 = (0, 6)

# Stage-1 nonzero-slope orbit table and slope-zero infinity matching
# from daniel-munro/leaps-in-bounds (cage-18-10-upper-2933522.py, nbcctwya).
TABLE = [
    (1, (15, 16, 2, 12, 6, 17, 11, 13, 5, 8, 4, 14, 3, 7, 0, 9, 1, 10)),
    (1, (9, 16, 7, 13, 2, 15, 4, 6, 14, 17, 10, 12, 5, 8, 3, 11, 0, 1)),
    (4, (4, 7, 5, 15, 13, 17, 11, 16, 6, 12, 1, 8, 0, 3, 9, 10, 2, 14)),
    (10, (10, 15, 6, 9, 3, 5, 1, 14, 11, 17, 4, 7, 12, 13, 0, 16, 2, 8)),
    (12, (3, 7, 8, 9, 10, 11, 12, 17, 6, 14, 1, 15, 4, 16, 2, 5, 0, 13)),
    (9, (9, 15, 7, 13, 8, 10, 6, 14, 4, 5, 0, 11, 2, 16, 3, 12, 1, 17)),
    (11, (4, 17, 2, 7, 8, 15, 6, 13, 11, 14, 10, 12, 1, 5, 3, 16, 0, 9)),
    (9, (15, 17, 7, 8, 2, 14, 6, 9, 4, 12, 3, 13, 10, 16, 5, 11, 0, 1)),
    (14, (10, 12, 1, 9, 8, 14, 11, 13, 15, 17, 6, 7, 3, 4, 0, 16, 2, 5)),
    (5, (4, 11, 9, 13, 5, 16, 14, 15, 0, 12, 7, 10, 2, 6, 1, 17, 3, 8)),
    (10, (16, 17, 5, 12, 7, 11, 4, 10, 1, 6, 13, 14, 3, 8, 9, 15, 0, 2)),
    (8, (8, 16, 2, 3, 5, 7, 10, 15, 0, 11, 6, 12, 9, 17, 1, 14, 4, 13)),
    (10, (7, 15, 6, 10, 4, 13, 12, 14, 3, 17, 1, 16, 8, 11, 2, 9, 0, 5)),
    (7, (4, 11, 9, 14, 5, 13, 1, 15, 6, 10, 7, 16, 8, 17, 2, 12, 0, 3)),
    (9, (8, 15, 9, 13, 5, 17, 2, 7, 0, 14, 11, 16, 1, 12, 3, 6, 4, 10)),
    (15, (10, 14, 3, 16, 13, 15, 5, 11, 4, 8, 1, 6, 2, 17, 7, 9, 0, 12)),
    (1, (15, 16, 10, 11, 4, 9, 1, 13, 12, 14, 7, 8, 2, 17, 0, 6, 3, 5)),
    (1, (11, 13, 7, 15, 9, 10, 8, 16, 4, 14, 1, 12, 5, 6, 0, 3, 2, 17)),
]
AT_SLOPE_ZERO = (15, 17, 12, 14, 11, 13, 9, 10, 8, 16, 5, 7, 3, 6, 2, 4, 0, 1)

# Stage-2 shifted-transversal pole spokes: e -> (shift_u, matching_pairs_on_1..16)
POLE_SHIFT = {
    0: (1, (1, 2, 3, 14, 4, 6, 5, 13, 7, 10, 8, 15, 9, 11, 12, 16)),
    1: (1, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    2: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    3: (4, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    6: (2, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    8: (2, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    9: (2, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    11: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    12: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    13: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    14: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    15: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
    16: (0, (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)),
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

    # Compute slope = Re(LAMBDA * z / KAPPA) for each h < H - 1
    ikappa = inverse(KAPPA)
    lam_ik = mul(LAMBDA, ikappa)
    h_aff = np.arange(H - 1)
    z_aff = dec(h_aff // q)
    slope_h = np.empty(H, dtype=np.int64)
    slope_h[:H - 1] = mul(lam_ik, z_aff)[0]
    slope_h[H - 1] = 0

    targets = np.array([t for t, _ in TABLE], dtype=np.int64)
    spokes = np.array([ee in POLE_SHIFT for ee in range(k)], dtype=bool)
    gone_stage1 = (h < H - 1) & ((a * slope_h[h]) % q == targets[e])
    gone = gone_stage1 | ((h == H - 1) & spokes[e])

    mate_lo = np.full(L, -1, np.int64)
    # Stage 1 finite orbit matchings
    for ee, (tgt, pairs) in enumerate(TABLE):
        sel = np.flatnonzero(gone_stage1 & (e == ee))
        aa = a[sel]
        for x, y in zip(pairs[::2], pairs[1::2]):
            px = ln[sel, q] if x == q else ln[sel, (aa * x) % q]
            py = ln[sel, q] if y == q else ln[sel, (aa * y) % q]
            lo = np.minimum(px, py)
            hi = np.maximum(px, py)
            assert (mate_lo[hi] < 0).all()
            mate_lo[hi] = lo

    # Stage 1 slope-zero infinity lines
    gone_inf = np.zeros(H, bool)
    sz_h = np.flatnonzero(slope_h[:H - 1] == 0)
    gone_inf[sz_h] = True
    for x, y in zip(AT_SLOPE_ZERO[::2], AT_SLOPE_ZERO[1::2]):
        px = sz_h * k + x
        py = sz_h * k + y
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
    assert n == 2933454, f"Expected 2933454, got {n}"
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
