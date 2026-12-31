"""A 17-regular graph of diameter four on 19,456 vertices.

The controller has four layers, each with a position modulo 19.
Every controller vertex carries a copy of F4^4. Each row below lifts
an undirected controller edge by four matchings of the two copies.
A seventeenth edge at each vertex completes the graph. Translation by
one position preserves the edges and leaves only 1,024 roots to check.

A byte encodes four F4 coordinates, least significant pair of bits first.
The digits 0,1,2,3 stand for 0,1,w,w^2, where w^2 = w+1.
"""
import sys


# Source and target layers, position shift, direction, Frobenius flag,
# translation, and four rows of the map over F4.
EDGES = (
    (0, 2, 13, 64, 0, 0, (1, 4, 65, 152)),
    (0, 1, 2, 80, 0, 1, (4, 215, 2, 62)),
    (0, 3, 17, 76, 0, 0, (138, 126, 2, 153)),
    (2, 0, 2, 18, 0, 0, (4, 209, 39, 56)),
    (1, 3, 17, 83, 0, 0, (64, 4, 90, 9)),
    (2, 1, 18, 75, 1, 8, (28, 16, 160, 3)),
    (3, 1, 15, 104, 1, 2, (1, 173, 129, 43)),
    (2, 3, 16, 4, 0, 0, (1, 16, 143, 58)),
)
N = 4 * 19 * 256


def mul(a, b):
    return 1 + (a + b - 2) % 3 if a and b else 0


def scale(t, v):
    return sum(mul(t, (v >> s) & 3) << s for s in range(0, 8, 2))


def transform(x, rows, square):
    y = 0
    for j, row in enumerate(rows):
        for s in range(0, 8, 2):
            u = (x >> s) & 3
            if square:
                u = mul(u, u)
            y ^= mul((row >> s) & 3, u) << (2*j)
    return y


def vertex(layer, p, x):
    return 256 * (19*layer + p % 19) + x


def graph():
    # Store the smaller endpoint once at the larger endpoint.
    low = [[] for _ in range(N)]

    def connect(a, b):
        if a < b:
            low[b].append(a)
        else:
            low[a].append(b)

    for i, j, shift, direction, square, offset, rows in EDGES:
        image = [transform(x, rows, square) ^ offset for x in range(256)]
        for t in range(4):
            delta = scale(t, direction)
            for p in range(19):
                u, v = vertex(i, p, 0), vertex(j, p + shift, 0)
                for x in range(256):
                    connect(u + x, v + image[x ^ delta])

    for p in range(19):
        for x in range(256):
            connect(vertex(0, p, x), vertex(1, p + 6, x))
            for i, mask in ((2, 41), (3, 62)):
                if x < (x ^ mask):
                    connect(vertex(i, p, x), vertex(i, p, x ^ mask))
    return low


def sparse6(low):
    out = bytearray(b":~")
    out.extend(63 + ((N >> s) & 63) for s in (12, 6, 0))
    width = (N - 1).bit_length()
    buffer = bits = last = 0

    def write(step, value):
        nonlocal bits, buffer
        buffer = (buffer << (width + 1)) | (step << width) | value
        bits += width + 1
        while bits >= 6:
            bits -= 6
            out.append(63 + (buffer >> bits))
            buffer &= (1 << bits) - 1

    for v, row in enumerate(low):
        for u in sorted(row):
            if v > last + 1:
                write(0, v)
                last = v
            write(int(v > last), u)
            last = v
    if bits:
        gap = 6 - bits
        out.append(63 + (buffer << gap) + (1 << gap) - 1)
    return out


if __name__ == "__main__":
    stream = sys.stdout.buffer
    stream.write(sparse6(graph()) + b"\n")
    images = (str(vertex(i, p+1, x))
              for i in range(4) for p in range(19) for x in range(256))
    stream.write(" ".join(images).encode("ascii") + b"\n")
