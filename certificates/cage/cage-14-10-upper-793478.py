"""A 14-regular graph of girth 10 on 793478 vertices, with a cyclic group of automorphisms.

Start from the incidence graph of the split Cayley hexagon H(q), q = 13: (q+1)-regular, girth 12, on
2(q^6-1)/(q-1) = 804468 vertices.  Points are the 1-spaces <x> of trace-zero split octonions with x^2 = 0
(Zorn's vector matrices x = [[a, v], [w, -a]], written as the 7 coordinates a, v, w), and lines are the
2-spaces <x, y> of such elements with xy = 0.  T is a collineation of order 157 with no fixed point or line.

Then delete whole orbits of <T>: 70 orbits, 10990 vertices.  The q+1 neighbours of each deleted vertex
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

Q = 13
N = 157
T = np.array([0, 7, 1, 8, 6, 8, 8,
              3, 0, 9, 10, 11, 1, 7,
              0, 4, 1, 9, 2, 3, 6,
              8, 10, 2, 0, 3, 3, 7,
              0, 7, 5, 6, 3, 11, 9,
              2, 10, 3, 5, 0, 11, 1,
              5, 8, 8, 2, 3, 3, 7], dtype=np.int64).reshape(7, 7)
# vertex: partner of each neighbour, as positions in the increasing list of the vertex's neighbours
DELETED = {
    408998: (2, 6, 0, 5, 11, 3, 1, 9, 10, 7, 8, 4, 13, 12),
    411182: (1, 0, 5, 6, 12, 2, 3, 8, 7, 10, 9, 13, 4, 11),
    415550: (1, 0, 8, 9, 13, 6, 5, 12, 2, 3, 11, 10, 7, 4),
    419920: (13, 6, 5, 10, 12, 2, 1, 8, 7, 11, 3, 9, 4, 0),
    426467: (2, 9, 0, 11, 13, 6, 5, 8, 7, 1, 12, 3, 10, 4),
    441932: (7, 4, 6, 9, 1, 8, 2, 0, 5, 3, 13, 12, 11, 10),
    446303: (11, 8, 5, 10, 7, 2, 12, 4, 1, 13, 3, 0, 6, 9),
    455035: (5, 4, 6, 10, 1, 0, 2, 12, 9, 8, 3, 13, 7, 11),
    455082: (2, 7, 0, 4, 3, 9, 10, 1, 11, 5, 6, 8, 13, 12),
    459398: (6, 8, 7, 4, 3, 13, 0, 2, 1, 12, 11, 10, 9, 5),
    467979: (4, 13, 10, 6, 0, 9, 3, 8, 7, 5, 2, 12, 11, 1),
    469543: (7, 2, 1, 12, 6, 9, 4, 0, 13, 5, 11, 10, 3, 8),
    474529: (4, 8, 10, 6, 0, 7, 3, 5, 1, 12, 2, 13, 9, 11),
    478905: (6, 8, 12, 4, 3, 7, 0, 5, 1, 10, 9, 13, 2, 11),
    480928: (1, 0, 4, 5, 2, 3, 13, 9, 12, 7, 11, 10, 8, 6),
    485452: (5, 12, 8, 13, 10, 0, 7, 6, 2, 11, 4, 9, 1, 3),
    492991: (1, 0, 13, 10, 11, 9, 8, 12, 6, 5, 3, 4, 7, 2),
    493333: (6, 9, 12, 4, 3, 13, 0, 10, 11, 1, 7, 8, 2, 5),
    496201: (13, 10, 8, 12, 7, 6, 5, 4, 2, 11, 1, 9, 3, 0),
    509307: (11, 7, 13, 4, 3, 12, 10, 1, 9, 8, 6, 0, 5, 2),
    522232: (6, 7, 11, 12, 13, 8, 0, 1, 5, 10, 9, 2, 3, 4),
    525627: (2, 8, 0, 12, 10, 13, 9, 11, 1, 6, 4, 7, 3, 5),
    528799: (1, 0, 12, 10, 9, 11, 8, 13, 6, 4, 3, 5, 2, 7),
    530977: (2, 10, 0, 4, 3, 8, 7, 6, 5, 11, 1, 9, 13, 12),
    537044: (10, 3, 8, 1, 12, 7, 11, 5, 2, 13, 0, 6, 4, 9),
    537534: (13, 4, 9, 6, 1, 10, 3, 12, 11, 2, 5, 8, 7, 0),
    554835: (1, 0, 13, 12, 11, 8, 7, 6, 5, 10, 9, 4, 3, 2),
    563569: (12, 5, 6, 4, 3, 1, 2, 10, 11, 13, 7, 8, 0, 9),
    590963: (3, 13, 7, 0, 12, 11, 9, 2, 10, 6, 8, 5, 4, 1),
    591798: (11, 6, 9, 13, 8, 7, 1, 5, 4, 2, 12, 0, 10, 3),
    600525: (10, 3, 12, 1, 13, 6, 5, 11, 9, 8, 0, 7, 2, 4),
    606894: (13, 4, 12, 5, 1, 3, 9, 10, 11, 6, 7, 8, 2, 0),
    615653: (4, 11, 7, 8, 0, 10, 12, 2, 3, 13, 5, 1, 6, 9),
    617828: (9, 2, 1, 5, 7, 3, 11, 4, 10, 0, 8, 6, 13, 12),
    626761: (7, 9, 5, 4, 3, 2, 10, 0, 12, 1, 6, 13, 8, 11),
    633121: (10, 13, 7, 8, 11, 9, 12, 2, 3, 5, 0, 4, 6, 1),
    643868: (8, 4, 6, 12, 1, 11, 2, 9, 0, 7, 13, 5, 3, 10),
    648238: (8, 9, 6, 7, 11, 10, 2, 3, 0, 1, 5, 4, 13, 12),
    656975: (12, 13, 10, 7, 6, 8, 4, 3, 5, 11, 2, 9, 0, 1),
    664190: (6, 3, 5, 1, 12, 2, 0, 9, 11, 7, 13, 8, 4, 10),
    665538: (3, 2, 1, 0, 10, 11, 13, 9, 12, 7, 4, 5, 8, 6),
    672953: (5, 3, 6, 1, 13, 0, 2, 12, 9, 8, 11, 10, 7, 4),
    680831: (10, 8, 11, 9, 12, 7, 13, 5, 1, 3, 0, 2, 4, 6),
    683016: (3, 13, 9, 0, 10, 8, 7, 6, 5, 2, 4, 12, 11, 1),
    685204: (9, 12, 5, 11, 7, 2, 8, 4, 6, 0, 13, 3, 1, 10),
    686053: (1, 0, 5, 10, 11, 2, 8, 9, 6, 7, 3, 4, 13, 12),
    687378: (7, 9, 10, 11, 8, 6, 5, 0, 4, 1, 2, 3, 13, 12),
    689568: (5, 13, 6, 11, 8, 0, 2, 12, 4, 10, 9, 3, 7, 1),
    693760: (13, 10, 12, 11, 8, 6, 5, 9, 4, 7, 1, 3, 2, 0),
    700318: (6, 10, 13, 11, 7, 8, 0, 4, 5, 12, 1, 3, 9, 2),
    704685: (10, 12, 8, 5, 7, 3, 11, 4, 2, 13, 0, 6, 1, 9),
    715600: (11, 8, 9, 5, 10, 3, 7, 6, 1, 2, 4, 0, 13, 12),
    722505: (7, 4, 9, 12, 1, 10, 8, 0, 6, 2, 5, 13, 3, 11),
    724168: (12, 7, 11, 8, 6, 9, 4, 1, 3, 5, 13, 2, 0, 10),
    736127: (3, 4, 12, 0, 1, 11, 9, 8, 7, 6, 13, 5, 2, 10),
    737271: (9, 7, 6, 11, 13, 12, 2, 1, 10, 0, 8, 3, 5, 4),
    737800: (12, 6, 5, 11, 13, 2, 1, 8, 7, 10, 9, 3, 0, 4),
    739456: (12, 9, 6, 8, 11, 7, 2, 5, 3, 1, 13, 4, 0, 10),
    739982: (3, 11, 4, 0, 2, 7, 10, 5, 12, 13, 6, 1, 8, 9),
    743824: (12, 3, 7, 1, 9, 10, 8, 2, 6, 4, 5, 13, 0, 11),
    757109: (8, 9, 6, 7, 11, 13, 2, 3, 0, 1, 12, 4, 10, 5),
    760006: (9, 4, 7, 5, 1, 3, 11, 2, 12, 0, 13, 6, 8, 10),
    774241: (13, 12, 5, 11, 6, 2, 4, 9, 10, 7, 8, 3, 1, 0),
    776239: (10, 13, 11, 5, 12, 3, 7, 6, 9, 8, 0, 2, 4, 1),
    780613: (12, 10, 8, 9, 7, 13, 11, 4, 2, 3, 1, 6, 0, 5),
    784984: (4, 12, 9, 11, 0, 13, 8, 10, 6, 2, 7, 3, 1, 5),
    785356: (2, 10, 0, 7, 5, 4, 12, 3, 9, 8, 1, 13, 6, 11),
    793900: (11, 2, 1, 5, 10, 3, 13, 9, 12, 7, 4, 0, 8, 6),
    796456: (12, 8, 9, 5, 11, 3, 10, 13, 1, 2, 6, 4, 0, 7),
    802465: (5, 2, 1, 7, 9, 0, 12, 3, 11, 4, 13, 8, 6, 10),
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
    assert len(u) == n * (Q + 1) // 2 and n == 793478
    out = sys.stdout.buffer
    for piece in sparse6(n, np.minimum(u, v), np.maximum(u, v)):
        out.write(piece)
    out.write(" ".join(map(str, number[move[keep]].tolist())).encode() + b"\n")


if __name__ == "__main__":
    main()
