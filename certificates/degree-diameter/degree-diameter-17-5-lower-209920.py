"""A 17-regular graph of diameter five on 209,920 vertices.

Each vertex is (i, z, x) with i modulo 5, z modulo 41, x in F4^5.
There are two forward moves on (i,z). Both increase i by one, and the
second adds 10^i to z. The image of a fibre vector under either move
is M(x^2) + t*d for t in F4, with squaring coordinate by coordinate.
The matching x -> x + 355 supplies the last incident edge.

A vector uses five two-bit digits from low to high. They represent
0, 1, w, w^2 in F4, where w^2 = w+1. Thus addition is XOR. The rows
below give images of the basis vectors after the squaring step.
"""
import sys


FIBRE = 1024
N = 5 * 41 * FIBRE
MAPS = (
    (4, 690, 954, 403, 897),
    (95, 308, 64, 473, 620),
)


def mul(a, b):
    return 1 + (a + b - 2) % 3 if a and b else 0


def table(kind):
    out = []
    back = [[] for _ in range(FIBRE)]
    for x in range(FIBRE):
        image = 0
        for j, v in enumerate(MAPS[kind]):
            c = (x >> (2 * j)) & 3
            c = mul(c, c)
            for shift in range(0, 10, 2):
                image ^= mul(c, (v >> shift) & 3) << shift
        # d is coordinate vector 1 for kind 0 and 3 for kind 1.
        row = [image ^ (t << (2 + 4 * kind)) for t in range(4)]
        out.append(row)
        for y in row:
            back[y].append(x)
    return out, back


def base(i, z):
    return FIBRE * (41 * (i % 5) + z % 41)


def rows():
    # Emit each smaller neighbour at the larger endpoint.
    tables = [table(k) for k in range(2)]
    for i in range(5):
        for z in range(41):
            blocks = []
            if i:
                for k, (_, back) in enumerate(tables):
                    u = base(i - 1, z - k * 10**(i-1))
                    blocks.append((u, back))
            if i == 4:
                for k, (out, _) in enumerate(tables):
                    blocks.append((base(0, z + k * 10**i), out))
            here = base(i, z)
            for x in range(FIBRE):
                row = [u + y for u, block in blocks for y in block[x]]
                if (x ^ 355) < x:
                    row.append(here + (x ^ 355))
                yield here + x, sorted(row)


def sparse6():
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
    # These permutations act transitively on the 205 controller positions.
    for f in (lambda i, z: base(i, z + 1), lambda i, z: base(i + 1, 10*z)):
        for i in range(5):
            for z in range(41):
                u = f(i, z)
                line = " ".join(str(u + x) for x in range(FIBRE))
                stream.write(line.encode("ascii"))
                stream.write(b"\n" if (i, z) == (4, 40) else b" ")
