"""A graph of order 277020, maximum degree 19 and diameter five.

The controller has 12 layers of 95 positions. Vertex (i,z,x) carries
a vector x in F3^5, encoded in base three, low digit first.
The kth move adds a to i and b * R**i to z. Its vector update
is M(x + t e_k) + c for t in F3. The three moves and their reverses
give 18 neighbours. At x != 0 we also connect x to -x.
"""
import sys


LAYERS, POSITIONS, R = 12, 95, 7
FIBRE = 243
N = FIBRE * LAYERS * POSITIONS
# Each entry gives a, b, the five images of basis vectors and offset c.
MOVES = (
    (4, 18, (241, 4, 101, 17, 67), 46),
    (5, 0, (54, 26, 66, 229, 10), 108),
    (5, 1, (72, 130, 218, 219, 116), 201),
)


def digits(x):
    return [(x // 3**i) % 3 for i in range(5)]


def pack(v):
    return sum((c % 3) * 3**i for i, c in enumerate(v))


def tables(k, basis, offset):
    columns = list(map(digits, basis))
    out = [[] for _ in range(FIBRE)]
    back = [[] for _ in range(FIBRE)]
    for x in range(FIBRE):
        for t in range(3):
            u = digits(x)
            u[k] += t
            y = pack(c + sum(a*b for a, b in zip(row, u))
                     for c, row in zip(digits(offset), zip(*columns)))
            out[x].append(y)
            back[y].append(x)
    return out, back


def base(i, z):
    return FIBRE * (POSITIONS * (i % LAYERS) + z % POSITIONS)


def rows():
    # Stream neighbours of smaller index, so each edge appears once.
    maps = [tables(k, *move[2:]) for k, move in enumerate(MOVES)]
    powers = [pow(R, i, POSITIONS) for i in range(LAYERS)]
    negate = [pack(-t for t in digits(x)) for x in range(FIBRE)]
    for i in range(LAYERS):
        for z in range(POSITIONS):
            here = base(i, z)
            blocks = []
            for (a, b, *_), (out, back) in zip(MOVES, maps):
                u = base(i+a, z + b * powers[i])
                v = base(i-a, z - b * powers[(i-a) % LAYERS])
                if u < here:
                    blocks.append((u, out))
                if v < here:
                    blocks.append((v, back))
            for x in range(FIBRE):
                row = [u + y for u, block in blocks for y in block[x]]
                if negate[x] < x:
                    row.append(here + negate[x])
                yield here + x, sorted(row)


def sparse6():
    out = bytearray(b":~~")
    out.extend(63 + ((N >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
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

    for v, row in rows():
        for u in row:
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
    stream.write(sparse6() + b"\n")
    # The two permutations together act transitively on all positions.
    for f in (lambda i, z: base(i, z+1), lambda i, z: base(i+1, R*z)):
        for i in range(LAYERS):
            for z in range(POSITIONS):
                u = f(i, z)
                line = " ".join(str(u + x) for x in range(FIBRE))
                stream.write(line.encode("ascii"))
                end = (i == LAYERS-1 and z == POSITIONS-1)
                stream.write(b"\n" if end else b" ")
