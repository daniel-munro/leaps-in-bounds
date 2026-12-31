"""An 11-regular graph of girth ten on 157,464 vertices.

Use four copies of the 9-regular graph with edge shifts
f(a,b) = (ab, a^2 b, a b^2, L(a^2 b^2)), L(r+s i)=r-s.
Here F_9 uses i^2=-1, and r+3*s encodes r+s*i. The last coordinate
is in F_3. Connect consecutive copies cyclically by perfect matchings.
Each matching preserves the shore t and the label a=r+s*i, and adds
the shift given by match(). Its two F_9 coordinates use complementary
digits of a. The seven translations act on all fibers simultaneously.
"""
import sys

Q = 9
SIZE = 3**7
SIDE = Q * SIZE

def mul(a, b):
    s, r = divmod(a, 3)
    t, u = divmod(b, 3)
    return (r*u - s*t) % 3 + 3*((r*t + s*u) % 3)

def voltage(a, b):
    x = mul(a, b)
    z = mul(x, x)
    return x + 9*mul(a,x) + 81*mul(x,b) + 729*((z%3 - z//3) % 3)

def plus(x, y):
    z = 0
    p = 1
    while x or y:
        z += p*((x+y) % 3)
        x //= 3
        y //= 3
        p *= 3
    return z

def match(layer, t, a):
    s, r = divmod(a, 3)
    if layer % 2 == 0:
        c = (1+r if layer == 0 else -r) % 3 + 3*t
        return 9*c + 729*s
    c = (1+s if layer == 1 else -s) % 3 + 3*(1-t)
    return 81*c + 729*r

def sparse():
    # Skip vertices in the first left shore. All later vertices
    # have a nonempty list of smaller neighbours, in ascending order.
    n = 8 * SIDE
    k = (n-1).bit_length()
    out = bytearray([58,126,63+(n>>12),63+((n>>6)&63),63+(n&63)])
    buf = bits = 0
    def put(value):
        nonlocal buf, bits
        buf = (buf << (k+1)) | value
        bits += k+1
        while bits >= 6:
            bits -= 6
            out.append(63 + (buf >> bits))
            buf &= (1 << bits) - 1
    put(SIDE)
    for index in range(1,8):
        layer, shore = divmod(index, 2)
        for b in range(Q):
            backward = [plus(v,v) for v in (voltage(a,b) for a in range(Q))]
            lower = []
            if layer == 3:
                lower.append((shore*SIDE + b*SIZE, match(3,shore,b)))
            if layer:
                v = match(layer-1,shore,b)
                lower.append(((index-2)*SIDE + b*SIZE, plus(v,v)))
            if shore:
                for a, delta in enumerate(backward):
                    lower.append(((index-1)*SIDE + a*SIZE, delta))
            for y in range(SIZE):
                jump = (1 << k) if index > 1 or b or y else 0
                for offset, delta in lower:
                    put(jump + offset + plus(y,delta))
                    jump = 0
    if bits:
        out.append(63 + (buf << (6-bits)) + (1 << (6-bits))-1)
    return bytes(out)

def main():
    out = sys.stdout.buffer
    out.write(sparse() + b"\n")
    for j in range(7):
        e = 3**j
        shifted = [plus(x,e) for x in range(SIZE)]
        out.write(" ".join(str(k * SIZE + y) for k in range(8*Q)
                           for y in shifted).encode("ascii") + b"\n")

if __name__ == "__main__":
    main()
