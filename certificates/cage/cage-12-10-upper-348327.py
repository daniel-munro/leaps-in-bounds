"""A 12-regular graph of girth 10 on 348327 vertices, with a cyclic group of automorphisms.

Start from the incidence graph of the split Cayley hexagon H(q), q = 11: (q+1)-regular, girth 12, on
2(q^6-1)/(q-1) = 354312 vertices.  Points are the 1-spaces <x> of trace-zero split octonions with x^2 = 0
(Zorn's vector matrices x = [[a, v], [w, -a]], written as the 7 coordinates a, v, w), and lines are the
2-spaces <x, y> of such elements with xy = 0.  T is a collineation of order 133 with no fixed point or line.

Then delete whole orbits of <T>: 45 orbits, 5985 vertices.  The q+1 neighbours of each deleted vertex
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

Q = 11
N = 133
T = np.array([7, 5, 1, 5, 6, 2, 0,
              4, 4, 6, 4, 2, 1, 1,
              2, 0, 9, 0, 4, 6, 3,
              7, 8, 2, 6, 7, 7, 6,
              1, 4, 1, 9, 6, 3, 4,
              7, 8, 1, 9, 1, 8, 10,
              0, 10, 3, 10, 2, 0, 9], dtype=np.int64).reshape(7, 7)
# vertex: partner of each neighbour, as positions in the increasing list of the vertex's neighbours
DELETED = {
    16246: (5, 9, 8, 10, 7, 0, 11, 4, 2, 1, 3, 6),
    16256: (10, 4, 9, 7, 1, 11, 8, 3, 6, 2, 0, 5),
    16259: (1, 0, 5, 6, 9, 2, 3, 8, 7, 4, 11, 10),
    16274: (8, 2, 1, 6, 9, 11, 3, 10, 0, 4, 7, 5),
    16305: (1, 0, 4, 9, 2, 8, 7, 6, 5, 3, 11, 10),
    16320: (7, 3, 5, 1, 6, 2, 4, 0, 10, 11, 8, 9),
    16322: (4, 7, 6, 9, 0, 11, 2, 1, 10, 3, 8, 5),
    16394: (9, 7, 4, 6, 2, 8, 3, 1, 5, 0, 11, 10),
    16398: (5, 8, 9, 11, 6, 0, 4, 10, 1, 2, 7, 3),
    16426: (7, 10, 3, 2, 6, 8, 4, 0, 5, 11, 1, 9),
    16453: (11, 7, 8, 5, 6, 3, 4, 1, 2, 10, 9, 0),
    16465: (10, 7, 5, 11, 9, 2, 8, 1, 6, 4, 0, 3),
    16466: (7, 9, 3, 2, 10, 8, 11, 0, 5, 1, 4, 6),
    16555: (10, 11, 5, 7, 9, 2, 8, 3, 6, 4, 0, 1),
    16572: (5, 6, 7, 11, 8, 0, 1, 2, 4, 10, 9, 3),
    16595: (5, 3, 9, 1, 11, 0, 8, 10, 6, 2, 7, 4),
    16597: (3, 2, 1, 0, 8, 9, 7, 6, 4, 5, 11, 10),
    16637: (1, 0, 6, 7, 8, 10, 2, 3, 4, 11, 5, 9),
    16846: (7, 9, 11, 5, 8, 3, 10, 0, 4, 1, 6, 2),
    16852: (5, 10, 6, 9, 11, 0, 2, 8, 7, 3, 1, 4),
    16913: (11, 7, 5, 4, 3, 2, 8, 1, 6, 10, 9, 0),
    16995: (11, 8, 4, 5, 2, 3, 10, 9, 1, 7, 6, 0),
    16996: (11, 5, 8, 10, 7, 1, 9, 4, 2, 6, 3, 0),
    17213: (2, 3, 0, 1, 7, 8, 11, 4, 5, 10, 9, 6),
    17243: (10, 7, 5, 11, 9, 2, 8, 1, 6, 4, 0, 3),
    17276: (2, 5, 0, 11, 10, 1, 9, 8, 7, 6, 4, 3),
    17292: (6, 5, 4, 11, 2, 1, 0, 8, 7, 10, 9, 3),
    17385: (5, 3, 11, 1, 6, 0, 4, 8, 7, 10, 9, 2),
    17398: (2, 7, 0, 8, 5, 4, 9, 1, 3, 6, 11, 10),
    17422: (7, 2, 1, 4, 3, 6, 5, 0, 9, 8, 11, 10),
    17707: (8, 9, 6, 10, 7, 11, 2, 4, 0, 1, 3, 5),
    17742: (10, 11, 3, 2, 6, 8, 4, 9, 5, 7, 0, 1),
    18110: (8, 3, 5, 1, 10, 2, 7, 6, 0, 11, 4, 9),
    18151: (9, 8, 7, 5, 6, 3, 4, 2, 1, 0, 11, 10),
    18260: (5, 6, 3, 2, 10, 0, 1, 9, 11, 7, 4, 8),
    18345: (1, 0, 3, 2, 11, 7, 8, 5, 6, 10, 9, 4),
    18494: (2, 10, 0, 5, 6, 3, 4, 11, 9, 8, 1, 7),
    18559: (1, 0, 3, 2, 6, 10, 4, 11, 9, 8, 5, 7),
    18856: (8, 7, 3, 2, 11, 9, 10, 1, 0, 5, 6, 4),
    19372: (1, 0, 6, 10, 7, 9, 2, 4, 11, 5, 3, 8),
    19613: (7, 8, 9, 6, 10, 11, 3, 0, 1, 2, 4, 5),
    20058: (2, 10, 0, 9, 6, 8, 4, 11, 5, 3, 1, 7),
    21510: (6, 10, 3, 2, 5, 4, 0, 9, 11, 7, 1, 8),
    22091: (10, 3, 5, 1, 7, 2, 11, 4, 9, 8, 0, 6),
    25835: (3, 9, 6, 0, 5, 4, 2, 10, 11, 1, 7, 8),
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
    assert len(u) == n * (Q + 1) // 2 and n == 348327
    out = sys.stdout.buffer
    for piece in sparse6(n, np.minimum(u, v), np.maximum(u, v)):
        out.write(piece)
    out.write(" ".join(map(str, number[move[keep]].tolist())).encode() + b"\n")


if __name__ == "__main__":
    main()
