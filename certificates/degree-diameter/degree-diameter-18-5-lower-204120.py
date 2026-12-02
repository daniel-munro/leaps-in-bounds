"""Deterministic sparse6 generator for N(18, 5) >= 204120 via generalized route-chart lift.

Accompanies K. Hashimoto, "Generalized Route-Chart Lifts, Algebraic Universality
Obstructions, and Infinite Families for the Degree-Diameter Problem" (December 2026,
Zenodo DOI: 10.5281/zenodo.24732729; Lean 4 & C++ BFS suite: 10.5281/zenodo.24732795).
"""
import sys
import numpy as np


def build_gf(q):
    if q in (2, 3, 5, 7):
        add = np.array([[(i + j) % q for j in range(q)] for i in range(q)], dtype=np.int32)
        mul = np.array([[(i * j) % q for j in range(q)] for i in range(q)], dtype=np.int32)
    elif q == 4:
        add = np.array([[i ^ j for j in range(4)] for i in range(4)], dtype=np.int32)
        mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.int32)
    return add, mul


def encode_sparse6(adj):
    n, delta = adj.shape
    k = max(1, (n - 1).bit_length())
    if n < 63:
        head_vals = [n]
    elif n < 258048:
        head_vals = [63, (n >> 12) & 63, (n >> 6) & 63, n & 63]
    else:
        head_vals = [63, 63] + [(n >> (6 * j)) & 63 for j in range(5, -1, -1)]
    s_adj = np.sort(adj, axis=1)
    highs_2d = np.broadcast_to(np.arange(n, dtype=np.int64)[:, None], (n, delta))
    mask = s_adj < highs_2d
    high_arr = highs_2d[mask]
    low_arr = s_adj[mask].astype(np.int64)
    m = len(high_arr)
    prev_v = np.empty(m, dtype=np.int64)
    prev_v[0] = 0
    prev_v[1:] = high_arr[:-1]
    diff = high_arr - prev_v
    jumps = diff > 1
    n_pairs = m + int(np.sum(jumps))
    flags = np.zeros(n_pairs, dtype=np.uint8)
    xs = np.zeros(n_pairs, dtype=np.int64)
    jump_offsets = np.cumsum(jumps)
    low_pos = np.arange(m) + jump_offsets
    jump_pos = low_pos[jumps] - 1
    flags[jump_pos] = 1
    xs[jump_pos] = high_arr[jumps]
    non_jump = ~jumps
    flags[low_pos[non_jump]] = (diff[non_jump] == 1).astype(np.uint8)
    flags[low_pos[jumps]] = 0
    xs[low_pos] = low_arr
    shifts = np.arange(k - 1, -1, -1, dtype=np.int64)
    x_bits = ((xs[:, None] >> shifts[None, :]) & 1).astype(np.uint8)
    pair_bits = np.hstack([flags[:, None], x_bits]).ravel()
    padding = (-len(pair_bits)) % 6
    extra = [1] * padding if padding else []
    if extra:
        pair_bits = np.concatenate([pair_bits, np.array(extra, dtype=np.uint8)])
    six = pair_bits.reshape(-1, 6)
    vals = ((six[:,0]<<5)|(six[:,1]<<4)|(six[:,2]<<3)|(six[:,3]<<2)|(six[:,4]<<1)|six[:,5]) + 63
    return b":" + bytes(v + 63 for v in head_vals) + vals.astype(np.uint8).tobytes() + b"\n"


def emit_lift(step, q, s, A_list, B_list, is_active):
    add, mul = build_gf(q)
    V_c, rho = step.shape
    n_fib = q ** s
    delta = sum(q if is_active[t] else 1 for t in range(rho))
    coords = np.zeros((n_fib, s), dtype=np.int32)
    tmp = np.arange(n_fib, dtype=np.int32)
    for idx in range(s):
        coords[:, idx] = tmp % q
        tmp //= q
    pows = (q ** np.arange(s, dtype=np.int32))
    A = np.array(A_list, dtype=np.int32)
    B = np.array(B_list, dtype=np.int32)
    adj = np.empty((V_c * n_fib, delta), dtype=np.int32)
    col = 0
    for t in range(rho):
        ax = np.zeros((n_fib, s), dtype=np.int32)
        for j in range(s):
            for i in range(s):
                if A[t, i, j] != 0:
                    ax[:, i] = add[ax[:, i], mul[A[t, i, j], coords[:, j]]]
        nc = step[:, t][:, None] * n_fib
        if is_active[t]:
            for lam in range(q):
                y = add[ax, mul[lam, B[t]][None, :]]
                adj[:, col] = (nc + (y * pows[None, :]).sum(axis=1)[None, :]).ravel()
                col += 1
        else:
            y = add[ax, B[t][None, :]]
            adj[:, col] = (nc + (y * pows[None, :]).sum(axis=1)[None, :]).ravel()
            col += 1
    sys.stdout.buffer.write(encode_sparse6(adj))


def main():
    p, k_cyc = 7, 5
    inv_p = [0] + [pow(x, p - 2, p) for x in range(1, p)]

    def canon(a, b, c, d):
        a, b, c, d = a % p, b % p, c % p, d % p
        if c != 0:
            ic = inv_p[c]
            return ((a * ic) % p, (b * ic) % p, 1, (d * ic) % p)
        idv = inv_p[d]
        return ((a * idv) % p, (b * idv) % p, 0, 1)

    qrs = {pow(x, 2, p) for x in range(1, p)}
    id_m = (1, 0, 0, 1)
    pset = {id_m}
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    if (a * d - b * c) % p == 0:
                        continue
                    cm = canon(a, b, c, d)
                    if ((cm[0] * cm[3] - cm[1] * cm[2]) % p) in qrs:
                        pset.add(cm)
    plist = [id_m] + sorted(pset - {id_m})
    pidx = {m: i for i, m in enumerate(plist)}
    gens_raw = [[1, 6, 1, 3, 1], [4, 6, 1, 6, 4], [6, 0, 1, 5, 2], [2, 0, 1, 1, 3], [0, 6, 1, 1, 1], [6, 6, 1, 0, 4]]
    gens = [pidx[canon(g[0], g[1], g[2], g[3])] * k_cyc + g[4] for g in gens_raw]
    G_ord = len(plist) * k_cyc
    step = np.zeros((G_ord, len(gens)), dtype=np.int32)
    for c in range(G_ord):
        b1, d1 = divmod(c, k_cyc)
        a1, bb1, c1, dd1 = plist[b1]
        for t, g in enumerate(gens):
            b2, d2 = divmod(g, k_cyc)
            a2, bb2, c2, dd2 = plist[b2]
            cm = canon(a1*a2 + bb1*c2, a1*bb2 + bb1*dd2, c1*a2 + dd1*c2, c1*bb2 + dd1*dd2)
            step[c, t] = pidx[cm] * k_cyc + ((d1 + d2) % k_cyc)
    A = [[[2, 2, 1, 2, 0], [0, 2, 1, 2, 1], [1, 0, 0, 2, 2], [1, 0, 1, 2, 2], [2, 1, 0, 0, 0]], [[1, 1, 0, 1, 2], [1, 1, 0, 1, 0], [0, 0, 2, 1, 0], [0, 1, 2, 2, 1], [1, 0, 0, 2, 1]], [[1, 2, 1, 1, 2], [2, 2, 2, 2, 2], [1, 0, 1, 2, 2], [0, 0, 1, 2, 2], [0, 0, 0, 1, 1]], [[1, 1, 1, 1, 0], [2, 1, 2, 1, 1], [0, 0, 0, 1, 1], [0, 2, 2, 2, 2], [0, 1, 1, 1, 2]], [[0, 1, 2, 1, 2], [2, 2, 0, 1, 0], [1, 1, 0, 2, 2], [2, 2, 1, 1, 2], [1, 0, 2, 0, 0]], [[1, 0, 0, 1, 1], [0, 1, 2, 0, 1], [0, 1, 2, 1, 0], [2, 1, 0, 1, 2], [1, 1, 0, 0, 0]]]
    B = [[2, 1, 2, 0, 1], [2, 0, 1, 0, 0], [1, 0, 1, 0, 0], [1, 2, 0, 1, 2], [0, 2, 2, 0, 2], [2, 2, 0, 0, 2]]
    emit_lift(step, 3, 5, A, B, [1] * len(gens))


if __name__ == "__main__":
    main()
