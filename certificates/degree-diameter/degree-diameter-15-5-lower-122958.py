"""Prints, as sparse6, Rishabh Rajiv's 15-regular graph of diameter 5 on 122958 vertices
(doi:10.5281/zenodo.24817972, file record_15_5_122958.json, CC BY 4.0).

It is a lift of a 5-regular base graph B on 506 vertices, with fibre GF(3)^5 (243 vertices).
B is the lift of a 2-vertex graph with voltages in H = Z_23 x|_2 Z_11 (order 253): an element of H
is x * 11 + y, with (x1, y1)(x2, y2) = (x1 + 2^y1 x2 mod 23, y1 + y2 mod 11), and base vertex
u * 253 + g, for u in {0, 1} and g in H. Each of the 10 darts e of the 2-vertex graph goes to
vertex DST[e] and carries a voltage; base vertex (u, g) is joined along dart e to (DST[e], g h_e).
Each dart also carries an affine map of GF(3)^5: the vertex (b, x) of the lift is joined, along each
dart e at b, to the three vertices (b', M_e x + t d_e), t = 0, 1, 2, where b' is the end of e at b.
The reverse dart carries M_e^-1 and -M_e^-1 d_e, so the edges are undirected. Vertex (b, x) is
numbered b * 243 + x, with x read as base-3 digits, most significant first. All values below are
copied from the JSON file.
"""

N_H, M_H, R_H = 23, 11, 2
VA, VB, VS0 = [195, 118], [184, 23], 0
MATS = [
    [[2, 1, 2, 1, 1], [1, 2, 1, 1, 1], [1, 2, 1, 0, 1], [1, 0, 1, 1, 1], [0, 2, 1, 2, 0]],
    [[1, 1, 0, 0, 2], [1, 0, 1, 1, 1], [2, 1, 0, 0, 2], [0, 0, 0, 2, 2], [1, 2, 1, 1, 0]],
    [[0, 0, 1, 0, 0], [1, 1, 0, 1, 0], [2, 2, 1, 1, 2], [2, 2, 1, 0, 0], [1, 0, 1, 1, 2]],
    [[0, 2, 1, 2, 1], [1, 2, 2, 2, 2], [2, 1, 2, 0, 0], [1, 0, 2, 0, 1], [1, 1, 1, 1, 1]],
    [[1, 1, 2, 0, 2], [0, 2, 2, 2, 2], [0, 1, 0, 2, 2], [0, 0, 2, 0, 1], [2, 0, 0, 1, 0]],
]
VECS = [[0, 0, 0, 0, 1], [0, 0, 0, 1, 0], [0, 0, 2, 0, 0], [1, 1, 0, 2, 1], [0, 0, 2, 2, 0]]
DST = [0, 0, 1, 1, 1, 0, 0, 1, 1, 0]
OUT = [[0, 1, 4, 7, 8], [2, 3, 5, 6, 9]]
H, Q = N_H * M_H, 243


def h_mul(a, b):
    ax, ay = divmod(a, M_H)
    bx, by = divmod(b, M_H)
    return ((ax + pow(R_H, ay, N_H) * bx) % N_H) * M_H + (ay + by) % M_H


def h_inv(a):
    ax, ay = divmod(a, M_H)
    yi = -ay % M_H
    return (-pow(R_H, yi, N_H) * ax % N_H) * M_H + yi


def mat_inv(A):
    m = [[A[i][j] % 3 for j in range(5)] + [int(i == j) for j in range(5)] for i in range(5)]
    for c in range(5):
        p = next(r for r in range(c, 5) if m[r][c])
        m[c], m[p] = m[p], m[c]
        if m[c][c] == 2:
            m[c] = [2 * v % 3 for v in m[c]]
        for r in range(5):
            if r != c and m[r][c]:
                f = m[r][c]
                m[r] = [(v - f * w) % 3 for v, w in zip(m[r], m[c])]
    return [row[5:] for row in m]


def apply(A, v):
    return [sum(A[i][j] * v[j] for j in range(5)) % 3 for i in range(5)]


VOLT = [VA[0], h_inv(VA[0]), VA[1], h_inv(VA[1]), VB[0], h_inv(VB[0]), VB[1], h_inv(VB[1]), VS0, h_inv(VS0)]
AFF = []
for p in range(5):
    Mi = mat_inv(MATS[p])
    AFF.append((MATS[p], VECS[p]))
    AFF.append((Mi, [-c % 3 for c in apply(Mi, VECS[p])]))

DIGITS = [[x // 81 % 3, x // 27 % 3, x // 9 % 3, x // 3 % 3, x % 3] for x in range(Q)]
FIBRE = []  # FIBRE[e][t][x]: image of x along dart e with translation t
for M, d in AFF:
    imgs = [apply(M, v) for v in DIGITS]
    FIBRE.append([[sum(((y[i] + t * d[i]) % 3) * 3 ** (4 - i) for i in range(5)) for y in imgs] for t in range(3)])

n = 2 * H * Q
adj = [[] for _ in range(n)]
for u in range(2):
    for g in range(H):
        b = u * H + g
        for e in OUT[u]:
            nb = DST[e] * H + h_mul(g, VOLT[e])
            for t in range(3):
                img = FIBRE[e][t]
                for x in range(Q):
                    v, w = b * Q + x, nb * Q + img[x]
                    if v < w:
                        adj[w].append(v)

# sparse6: edges (v, w) with v < w, sorted by w then v.
k = (n - 1).bit_length()
bits = []
cur = 0
for w in range(n):
    for v in sorted(adj[w]):
        if w == cur:
            bits.append(0)
        elif w == cur + 1:
            bits.append(1)
            cur = w
        else:
            bits.append(1)
            bits.extend((w >> (k - 1 - i)) & 1 for i in range(k))
            bits.append(0)
            cur = w
        bits.extend((v >> (k - 1 - i)) & 1 for i in range(k))
pad = -len(bits) % 6
if k < 6 and cur == n - 2 and pad >= k:
    bits.append(0)
    pad -= 1
bits.extend([1] * pad)
out = [':']
if n <= 62:
    out.append(chr(n + 63))
elif n <= 258047:
    out.append(chr(126) + ''.join(chr(((n >> s) & 63) + 63) for s in (12, 6, 0)))
else:
    out.append(chr(126) * 2 + ''.join(chr(((n >> s) & 63) + 63) for s in (30, 24, 18, 12, 6, 0)))
for i in range(0, len(bits), 6):
    c = 0
    for b6 in bits[i:i + 6]:
        c = 2 * c + b6
    out.append(chr(c + 63))
print(''.join(out))
