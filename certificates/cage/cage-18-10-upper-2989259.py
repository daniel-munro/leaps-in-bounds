"""A 18-regular graph of girth 10 on 2989259 vertices, with a cyclic group of automorphisms.

Start from the incidence graph of the split Cayley hexagon H(q), q = 17: (q+1)-regular, girth 12, on
2(q^6-1)/(q-1) = 3017196 vertices.  Points are the 1-spaces <x> of trace-zero split octonions with x^2 = 0
(Zorn's vector matrices x = [[a, v], [w, -a]], written as the 7 coordinates a, v, w), and lines are the
2-spaces <x, y> of such elements with xy = 0.  T is a collineation of order 307 with no fixed point or line.

Then delete whole orbits of <T>: 91 orbits, 27937 vertices.  The q+1 neighbours of each deleted vertex
are joined in pairs, so the graph stays (q+1)-regular.  DELETED gives one vertex of each orbit and the
partner of each of its neighbours; T carries this to the rest of the orbit.  Deleting x and joining its
neighbours p and p' shortens a path p - x - p' by 1, so a cycle of H(q) loses 1 for each deleted vertex it
passes with its two neighbours paired.  The orbits and pairings were chosen by a local search so that no
cycle drops below 10.

Numbering: points by the base-q value of their normalised coordinates, then lines by those of the two rows
of their reduced echelon basis (last row first); the vertices left are renumbered in increasing order.
Output: sparse6 on the first line, then T as an automorphism, in the format of the cage checker.
"""
import sys

import numpy as np

Q = 17
N = 307
T = np.array([16, 3, 11, 10, 2, 4, 12,
              5, 8, 8, 13, 13, 7, 15,
              0, 12, 10, 6, 10, 0, 14,
              10, 5, 4, 12, 7, 0, 12,
              6, 8, 6, 4, 10, 5, 0,
              10, 1, 13, 3, 2, 13, 14,
              14, 0, 6, 0, 12, 6, 0], dtype=np.int64).reshape(7, 7)
# vertex: partner of each neighbour, as positions in the increasing list of the vertex's neighbours
DELETED = {
    89046: (9, 13, 15, 14, 7, 10, 16, 4, 12, 0, 5, 17, 8, 1, 3, 2, 6, 11),
    89052: (16, 10, 14, 12, 15, 13, 7, 6, 11, 17, 1, 8, 3, 5, 2, 4, 0, 9),
    89095: (17, 5, 14, 10, 6, 1, 4, 16, 9, 8, 3, 15, 13, 12, 2, 11, 7, 0),
    89109: (7, 14, 13, 4, 3, 6, 5, 0, 9, 8, 12, 16, 10, 2, 1, 17, 11, 15),
    89160: (13, 6, 14, 9, 7, 17, 1, 4, 16, 3, 11, 10, 15, 0, 2, 12, 8, 5),
    89264: (6, 4, 9, 11, 1, 16, 0, 15, 13, 2, 14, 3, 17, 8, 10, 7, 5, 12),
    89345: (17, 3, 14, 1, 12, 10, 7, 6, 11, 16, 5, 8, 4, 15, 2, 13, 9, 0),
    89407: (15, 14, 11, 10, 6, 8, 4, 16, 5, 12, 3, 2, 9, 17, 1, 0, 7, 13),
    89489: (3, 6, 5, 0, 16, 2, 1, 8, 7, 12, 15, 17, 9, 14, 13, 10, 4, 11),
    89659: (1, 0, 6, 13, 12, 15, 2, 9, 16, 7, 17, 14, 4, 3, 11, 5, 8, 10),
    89898: (7, 14, 16, 5, 15, 3, 11, 0, 12, 13, 17, 6, 8, 9, 1, 4, 2, 10),
    89903: (6, 17, 5, 10, 7, 2, 0, 4, 11, 15, 3, 8, 16, 14, 13, 9, 12, 1),
    89935: (14, 7, 13, 11, 10, 15, 12, 1, 9, 8, 4, 3, 6, 2, 0, 5, 17, 16),
    89956: (7, 13, 16, 10, 9, 6, 5, 0, 15, 4, 3, 17, 14, 1, 12, 8, 2, 11),
    89986: (2, 6, 0, 14, 5, 4, 1, 13, 12, 17, 15, 16, 8, 7, 3, 10, 11, 9),
    90087: (11, 13, 15, 8, 12, 16, 9, 14, 3, 6, 17, 0, 4, 1, 7, 2, 5, 10),
    90167: (6, 10, 16, 13, 5, 4, 0, 14, 11, 12, 1, 8, 9, 3, 7, 17, 2, 15),
    90253: (16, 2, 1, 13, 8, 10, 9, 14, 4, 6, 5, 15, 17, 3, 7, 11, 0, 12),
    90419: (4, 13, 11, 10, 0, 14, 17, 12, 9, 8, 3, 2, 7, 1, 5, 16, 15, 6),
    90495: (9, 11, 3, 2, 15, 16, 12, 10, 17, 0, 7, 1, 6, 14, 13, 4, 5, 8),
    90619: (13, 10, 7, 14, 6, 15, 4, 2, 12, 16, 1, 17, 8, 0, 3, 5, 9, 11),
    90643: (6, 16, 3, 2, 9, 15, 0, 17, 10, 4, 8, 13, 14, 11, 12, 5, 1, 7),
    90714: (6, 16, 10, 17, 14, 8, 0, 12, 5, 11, 2, 9, 7, 15, 4, 13, 1, 3),
    90811: (15, 7, 11, 8, 14, 9, 12, 1, 3, 5, 16, 2, 6, 17, 4, 0, 10, 13),
    90924: (8, 11, 4, 17, 2, 9, 12, 13, 0, 5, 14, 1, 6, 7, 10, 16, 15, 3),
    91040: (1, 0, 6, 7, 5, 4, 2, 3, 9, 8, 16, 17, 15, 14, 13, 12, 10, 11),
    91264: (2, 12, 0, 6, 15, 16, 3, 13, 11, 10, 9, 8, 1, 7, 17, 4, 5, 14),
    91351: (1, 0, 13, 15, 8, 9, 10, 14, 4, 5, 6, 12, 11, 2, 7, 3, 17, 16),
    91357: (7, 11, 17, 10, 14, 15, 13, 0, 9, 8, 3, 1, 16, 6, 4, 5, 12, 2),
    91408: (9, 12, 13, 11, 16, 17, 10, 15, 14, 0, 6, 3, 1, 2, 8, 7, 4, 5),
    91471: (6, 4, 12, 10, 1, 7, 0, 5, 17, 14, 3, 13, 2, 11, 9, 16, 15, 8),
    91501: (8, 14, 10, 17, 12, 15, 13, 16, 0, 11, 2, 9, 4, 6, 1, 5, 7, 3),
    91521: (16, 2, 1, 8, 14, 10, 11, 15, 3, 17, 5, 6, 13, 12, 4, 7, 0, 9),
    91615: (14, 2, 1, 17, 8, 11, 16, 15, 4, 12, 13, 5, 9, 10, 0, 7, 6, 3),
    91722: (9, 7, 12, 16, 17, 14, 11, 1, 15, 0, 13, 6, 2, 10, 5, 8, 3, 4),
    91725: (9, 12, 4, 14, 2, 13, 16, 11, 15, 0, 17, 7, 1, 5, 3, 8, 6, 10),
    91733: (11, 12, 3, 2, 16, 13, 9, 17, 14, 6, 15, 0, 1, 5, 8, 10, 4, 7),
    91798: (2, 3, 0, 1, 17, 8, 12, 15, 5, 13, 11, 10, 6, 9, 16, 7, 14, 4),
    92105: (3, 8, 6, 0, 7, 11, 2, 4, 1, 12, 16, 5, 9, 15, 17, 13, 10, 14),
    92185: (17, 8, 3, 2, 16, 12, 10, 11, 1, 14, 6, 7, 5, 15, 9, 13, 4, 0),
    92196: (16, 2, 1, 6, 8, 10, 3, 12, 4, 17, 5, 15, 7, 14, 13, 11, 0, 9),
    92213: (6, 8, 4, 11, 2, 10, 0, 16, 1, 14, 5, 3, 15, 17, 9, 12, 7, 13),
    92377: (11, 2, 1, 13, 8, 9, 7, 6, 4, 5, 15, 0, 16, 3, 17, 10, 12, 14),
    92382: (14, 6, 5, 17, 11, 2, 1, 13, 9, 8, 16, 4, 15, 7, 0, 12, 10, 3),
    92669: (15, 5, 17, 14, 16, 1, 8, 10, 6, 11, 7, 9, 13, 12, 3, 0, 4, 2),
    92720: (1, 0, 9, 7, 15, 8, 17, 3, 5, 2, 11, 10, 16, 14, 13, 4, 12, 6),
    92727: (2, 12, 0, 15, 8, 14, 7, 6, 4, 17, 16, 13, 1, 11, 5, 3, 10, 9),
    92867: (11, 14, 5, 9, 12, 2, 17, 16, 15, 3, 13, 0, 4, 10, 1, 8, 7, 6),
    92928: (3, 9, 13, 0, 15, 11, 10, 17, 12, 1, 6, 5, 8, 2, 16, 4, 14, 7),
    93075: (2, 13, 0, 10, 16, 12, 7, 6, 15, 11, 3, 9, 5, 1, 17, 8, 4, 14),
    93372: (4, 7, 5, 14, 0, 2, 9, 1, 10, 6, 8, 17, 15, 16, 3, 12, 13, 11),
    93424: (12, 11, 5, 10, 16, 2, 15, 13, 14, 17, 3, 1, 0, 7, 8, 6, 4, 9),
    93477: (6, 8, 4, 10, 2, 14, 0, 17, 1, 13, 3, 16, 15, 9, 5, 12, 11, 7),
    93541: (8, 5, 17, 12, 10, 1, 15, 9, 0, 7, 4, 13, 3, 11, 16, 6, 14, 2),
    93604: (9, 6, 13, 17, 11, 10, 1, 12, 14, 0, 5, 4, 7, 2, 8, 16, 15, 3),
    93688: (4, 9, 6, 8, 0, 15, 2, 13, 3, 1, 16, 17, 14, 7, 12, 5, 10, 11),
    93801: (16, 8, 9, 11, 10, 14, 13, 17, 1, 2, 4, 3, 15, 6, 5, 12, 0, 7),
    93806: (17, 16, 4, 12, 2, 13, 7, 6, 11, 10, 9, 8, 3, 5, 15, 14, 1, 0),
    93894: (2, 7, 0, 11, 15, 6, 5, 1, 13, 12, 14, 3, 9, 8, 10, 4, 17, 16),
    93958: (12, 17, 14, 6, 9, 13, 3, 16, 10, 4, 8, 15, 0, 5, 2, 11, 7, 1),
    94042: (15, 4, 6, 8, 1, 9, 2, 17, 3, 5, 16, 13, 14, 11, 12, 0, 10, 7),
    94059: (3, 10, 5, 0, 16, 2, 13, 14, 11, 15, 1, 8, 17, 6, 7, 9, 4, 12),
    94144: (17, 9, 6, 4, 3, 13, 2, 15, 11, 1, 12, 8, 10, 5, 16, 7, 14, 0),
    94475: (7, 13, 8, 9, 6, 16, 4, 0, 2, 3, 17, 12, 11, 1, 15, 14, 5, 10),
    94494: (15, 7, 5, 4, 3, 2, 9, 1, 16, 6, 17, 12, 11, 14, 13, 0, 8, 10),
    94517: (6, 3, 15, 1, 14, 17, 0, 10, 16, 13, 7, 12, 11, 9, 4, 2, 8, 5),
    94609: (3, 9, 12, 0, 8, 13, 7, 6, 4, 1, 11, 10, 2, 5, 16, 17, 14, 15),
    94660: (7, 17, 6, 11, 5, 4, 2, 0, 12, 14, 16, 3, 8, 15, 9, 13, 10, 1),
    94701: (5, 17, 9, 12, 11, 0, 10, 8, 7, 2, 6, 4, 3, 16, 15, 14, 13, 1),
    95117: (2, 14, 0, 15, 11, 9, 10, 16, 13, 5, 6, 4, 17, 8, 1, 3, 7, 12),
    95289: (4, 10, 15, 11, 0, 7, 16, 5, 12, 13, 1, 3, 8, 9, 17, 2, 6, 14),
    95564: (14, 6, 7, 12, 8, 13, 1, 2, 4, 15, 17, 16, 3, 5, 0, 9, 11, 10),
    95573: (16, 14, 9, 12, 8, 10, 17, 15, 4, 2, 5, 13, 3, 11, 1, 7, 0, 6),
    95723: (14, 4, 10, 17, 1, 8, 16, 15, 5, 13, 2, 12, 11, 9, 0, 7, 6, 3),
    95957: (12, 16, 4, 5, 2, 3, 13, 9, 15, 7, 11, 10, 0, 6, 17, 8, 1, 14),
    96070: (16, 10, 11, 13, 7, 15, 12, 4, 9, 8, 1, 2, 6, 3, 17, 5, 0, 14),
    96149: (7, 11, 13, 15, 17, 9, 16, 0, 14, 5, 12, 1, 10, 2, 8, 3, 6, 4),
    96174: (12, 9, 6, 5, 16, 3, 2, 14, 11, 1, 13, 8, 0, 10, 7, 17, 4, 15),
    96376: (5, 13, 11, 4, 3, 0, 7, 6, 9, 8, 12, 2, 10, 1, 16, 17, 14, 15),
    98246: (13, 17, 12, 16, 10, 7, 11, 5, 14, 15, 4, 6, 2, 0, 8, 9, 3, 1),
    98638: (7, 8, 10, 11, 6, 13, 4, 0, 1, 12, 2, 3, 9, 5, 16, 17, 14, 15),
    99076: (8, 7, 16, 13, 6, 10, 4, 1, 0, 11, 5, 9, 14, 3, 12, 17, 2, 15),
    99381: (11, 5, 15, 4, 3, 1, 12, 16, 10, 14, 8, 0, 6, 17, 9, 2, 7, 13),
    99599: (1, 0, 7, 13, 17, 9, 11, 2, 12, 5, 16, 6, 8, 3, 15, 14, 10, 4),
    99788: (11, 3, 7, 1, 9, 16, 15, 2, 12, 4, 13, 0, 8, 10, 17, 6, 5, 14),
    100693: (7, 12, 3, 2, 6, 15, 4, 0, 16, 13, 14, 17, 1, 9, 10, 5, 8, 11),
    101689: (1, 0, 3, 2, 7, 9, 11, 4, 14, 5, 13, 6, 15, 10, 8, 12, 17, 16),
    101896: (6, 14, 12, 9, 17, 13, 0, 16, 15, 3, 11, 10, 2, 5, 1, 8, 7, 4),
    104309: (7, 10, 11, 14, 6, 17, 4, 0, 16, 15, 1, 2, 13, 12, 3, 9, 8, 5),
    109158: (9, 14, 7, 15, 11, 10, 8, 2, 6, 0, 5, 4, 17, 16, 1, 3, 13, 12),
    112721: (16, 5, 3, 2, 9, 1, 10, 12, 11, 4, 6, 8, 7, 14, 13, 17, 0, 15),
}

INV = np.array([0] + [pow(i, -1, Q) for i in range(1, Q)], dtype=np.int64)
POW = Q ** np.arange(6, -1, -1, dtype=np.int64)


def key(x):
    return x @ POW


def normalise(x):
    """scale each row so that its first nonzero coordinate is 1"""
    lead = np.argmax(x != 0, axis=1)
    return x * INV[x[np.arange(len(x)), lead]][:, None] % Q


def points():
    """all null trace-zero octonions up to scalars, by increasing key"""
    rows = [(np.arange(Q ** (6 - lead)), lead) for lead in range(6, -1, -1)]
    out = []
    for numbers, lead in rows:
        for part in np.array_split(numbers, 1 + len(numbers) // 4000000):
            x = np.zeros((len(part), 7), dtype=np.int64)
            x[:, lead] = 1
            for i in range(lead + 1, 7):
                x[:, i] = part // Q ** (6 - i) % Q
            out.append(x[(x[:, 0] ** 2 + (x[:, 1:4] * x[:, 4:7]).sum(axis=1)) % Q == 0])
    return np.concatenate(out)


def planes(x):
    """reduced echelon bases of the 3-spaces {y : trace y = 0, xy = 0}, which are the trace-zero parts of xO"""
    n = len(x)
    a, v, w = x[:, 0], x[:, 1:4], x[:, 4:7]
    m = np.zeros((n, 8, 8), dtype=np.int64)          # rows x e_j; columns trace, a, v, w
    zero = np.zeros(n, dtype=np.int64)
    # x [[1,0],[0,0]] = [[a,0],[w,0]] and x [[0,0],[0,1]] = [[0,v],[0,-a]]
    m[:, 0, 0], m[:, 0, 1], m[:, 0, 5:8] = a, a, w
    m[:, 1, 0], m[:, 1, 2:5] = -a, v
    for j in range(3):
        i, k = (j + 1) % 3, (j + 2) % 3
        # x [[0,e_j],[0,0]] = [[0, a e_j], [v x e_j, w_j]]
        m[:, 2 + j, 0], m[:, 2 + j, 2 + j] = w[:, j], a
        m[:, 2 + j, 5 + i], m[:, 2 + j, 5 + k] = v[:, k], -v[:, i]
        # x [[0,0],[e_j,0]] = [[v_j, -(w x e_j)], [-a e_j, 0]]
        m[:, 5 + j, 0], m[:, 5 + j, 1], m[:, 5 + j, 5 + j] = v[:, j], v[:, j], -a
        m[:, 5 + j, 2 + i], m[:, 5 + j, 2 + k] = -w[:, k], w[:, i]
    m %= Q
    # eliminate; the row with its pivot in the trace column is dropped, and the other three are trace zero
    rank = zero.copy()
    everyone = np.arange(n)
    for col in range(8):
        below = (m[:, :, col] != 0) & (np.arange(8)[None, :] >= rank[:, None])
        has = below.any(axis=1)
        rows = everyone[has]
        piv, r = np.argmax(below[has], axis=1), rank[has]
        pr = m[rows, piv].copy()
        m[rows, piv] = m[rows, r]
        pr = pr * INV[pr[:, col]][:, None] % Q
        m[rows, r] = 0
        m[rows] = (m[rows] - m[rows, :, col][:, :, None] * pr[:, None, :]) % Q
        m[rows, r] = pr
        rank[rows] += 1
    assert np.all(rank == 4) and np.all(m[:, 0, 0] == 1) and not m[:, 1:, 0].any()
    return m[:, 1:4, 1:]


def lines(x):
    """all lines, as (row1, row2) of their reduced echelon bases; row2 is the point of least key"""
    first, second = [], []
    for part in np.array_split(x, 1 + len(x) // 300000):
        b = planes(part)
        lead, pivots = np.argmax(part != 0, axis=1), np.argmax(b != 0, axis=2)
        for s in range(Q):
            sel = lead == pivots[:, 1]
            first.append((b[sel, 0] + s * b[sel, 2]) % Q)
            second.append(part[sel])
            sel = lead == pivots[:, 2]
            first.append((b[sel, 0] + s * b[sel, 1]) % Q)
            second.append(part[sel])
        first.append(b[sel, 1])
        second.append(part[sel])
    first, second = np.concatenate(first), np.concatenate(second)
    names = key(second) * Q**7 + key(first)
    order = np.argsort(names)
    return first[order], second[order], names[order]


def line_name(x, y):
    """the name of the line through distinct points x, y"""
    everyone = np.arange(len(x))
    lx, ly = np.argmax(x != 0, axis=1), np.argmax(y != 0, axis=1)
    swap = lx > ly
    x, y = np.where(swap[:, None], y, x), np.where(swap[:, None], x, y)
    same = lx == ly
    y = np.where(same[:, None], (y - x) % Q, y)
    y = normalise(y)
    x = (x - x[everyone, np.argmax(y != 0, axis=1)][:, None] * y) % Q
    return key(y) * Q**7 + key(x)


def find(names, wanted):
    at = np.searchsorted(names, wanted)
    assert np.array_equal(names[at], wanted)
    return at


def sparse6(n, u, v):
    """u < v: the ends of the edges; yields the line in pieces"""
    k = max(1, (n - 1).bit_length())
    names = np.sort(v * n + u)
    hi, lo = names // n, names % n
    del names
    prev = np.concatenate([[0], hi[:-1]])
    jump = hi > prev + 1
    at = np.arange(len(hi)) + np.cumsum(jump)
    tokens = np.empty(len(hi) + int(jump.sum()), dtype=np.int64)
    tokens[at] = lo | ((hi == prev + 1).astype(np.int64) << k)
    tokens[at[jump] - 1] = hi[jump] | (1 << k)
    del hi, lo, prev, jump, at
    yield bytes([58, 126, 126] + [63 + (n >> s & 63) for s in (30, 24, 18, 12, 6, 0)])
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
    step = 6 * 500000
    for i in range(0, len(tokens), step):
        bits = (tokens[i:i + step, None] >> np.arange(k, -1, -1) & 1).astype(np.uint8).ravel()
        bits = np.concatenate([bits, np.ones(-len(bits) % 6, dtype=np.uint8)])
        yield (bits.reshape(-1, 6) @ weights + 63).astype(np.uint8).tobytes()
    yield b"\n"


def build():
    pts = points()
    names = key(pts)
    count = len(pts)
    assert count == (Q**6 - 1) // (Q - 1) and np.all(np.diff(names) > 0)
    row1, row2, line_names = lines(pts)
    assert len(line_names) == count and np.all(np.diff(line_names) > 0)
    # the points on each line: row2, and row1 + t row2
    on = np.empty((count, Q + 1), dtype=np.int64)
    on[:, 0] = find(names, key(row2))
    for t in range(Q):
        on[:, t + 1] = find(names, key((row1 + t * row2) % Q))
    # T on points and on lines
    move = np.empty(2 * count, dtype=np.int64)
    move[:count] = find(names, key(normalise(pts @ T.T % Q)))
    move[count:] = count + find(line_names, line_name(normalise(row1 @ T.T % Q), normalise(row2 @ T.T % Q)))
    return count, on, move


def main():
    count, on, move = build()
    through = np.argsort(on.ravel(), kind="stable") // (Q + 1)          # the lines on each point, increasing
    keep = np.ones(2 * count, dtype=bool)
    new = []
    for vertex, partner in DELETED.items():
        if vertex < count:
            around = count + through[vertex * (Q + 1):(vertex + 1) * (Q + 1)]
        else:
            around = np.sort(on[vertex - count])
        assert len(partner) == Q + 1 and all(partner[j] == i != j for i, j in enumerate(partner))
        pairs = np.array([(around[i], around[j]) for i, j in enumerate(partner) if i < j])
        x = vertex
        for _ in range(N):
            assert keep[x]
            keep[x] = False
            new.append(pairs)
            x, pairs = move[x], move[pairs]
        assert x == vertex
    del through
    u = on.ravel()
    v = np.repeat(np.arange(count, 2 * count), Q + 1)
    old = keep[u] & keep[v]
    new = np.concatenate(new)
    assert keep[new].all()
    number = np.cumsum(keep) - 1
    n = int(keep.sum())
    u, v = number[np.concatenate([u[old], new[:, 0]])], number[np.concatenate([v[old], new[:, 1]])]
    assert len(u) == n * (Q + 1) // 2 and n == 2989259
    out = sys.stdout.buffer
    for piece in sparse6(n, np.minimum(u, v), np.maximum(u, v)):
        out.write(piece)
    out.write(" ".join(map(str, number[move[keep]].tolist())).encode() + b"\n")


if __name__ == "__main__":
    main()
