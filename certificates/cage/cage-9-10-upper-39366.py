"""A 9-regular bipartite graph with 39,366 vertices.

Use the additive group V = F_9^3 x F_3. For a,b in F_9, a left vertex
(a,x) is adjacent to (b,x+f(a,b)) on the right, where
f(a,b) = (ab, a^2 b, a b^2, L(a^2 b^2)) and L(r+s i)=r-s.
Elements of F_9 are r+3*s in code, with i^2=-1. Each side has nine
copies of V. Simultaneous translation in both copies of V gives the
seven automorphisms following the sparse6 line.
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

def sparse():
    # Start the first right vertex with a jump. Each further right
    # vertex can be reached by the increment on its first incident edge.
    n = 2 * SIDE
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
    for b in range(Q):
        backward = [plus(v,v) for v in (voltage(a,b) for a in range(Q))]
        for y in range(SIZE):
            for a, delta in enumerate(backward):
                jump = (1 << k) if a == 0 and (b or y) else 0
                put(jump + a*SIZE + plus(y,delta))
    if bits:
        out.append(63 + (buf << (6-bits)) + (1 << (6-bits))-1)
    return bytes(out)

def main():
    out = sys.stdout.buffer
    out.write(sparse() + b"\n")
    for j in range(7):
        e = 3**j
        shifted = [plus(x,e) for x in range(SIZE)]
        out.write(" ".join(str(k * SIZE + y) for k in range(2*Q)
                           for y in shifted).encode("ascii") + b"\n")

if __name__ == "__main__":
    main()
