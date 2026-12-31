"""A 10-regular graph of girth 9 with 76,545 vertices.

Take two copies of a 9-regular bipartite graph constructed as follows.
Let V = F_9^3 x F_3. For a,b in F_9, a left vertex (a,x) is adjacent
to (b,x+f(a,b)) on the right, where
f(a,b) = (ab, a^2 b, a b^2, L(a^2 b^2)) and L(r+s i)=r-s.
For t=0 (left) or 1 (right), match (a,x) in copy 0 to
(a,x+(0,0,a,t)) on the same shore of copy 1.
Delete the entire left fiber with a=0 in copy 0. For each deleted
vertex, pair its right neighbors of opposite nonzero labels, and
join its remaining right neighbor to its matching neighbor in copy 1.
Elements of F_9 are r+3*s in code, with i^2=-1. Simultaneous shifts
in V give the seven automorphisms following the sparse6 line.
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
    # Skip vertices in the first left shore. All later vertices
    # have a nonempty list of smaller neighbours, in ascending order.
    n = 4 * SIDE - SIZE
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
    put(SIDE - SIZE)
    for copy, shore in ((0,1), (1,0), (1,1)):
        for b in range(Q):
            h = 81*b + 729*shore
            shift = plus(h,h)
            backward = [plus(v,v) for v in (voltage(a,b) for a in range(Q))]
            for y in range(SIZE):
                jump = (1 << k) if copy or b or y else 0
                if copy:
                    if not shore and b == 0:
                        put(jump + SIDE - SIZE + y)
                    else:
                        put(jump + shore*SIDE + (b-1)*SIZE + plus(y,shift))
                    jump = 0
                if shore:
                    for a, delta in enumerate(backward):
                        if not copy and a == 0:
                            continue
                        put(jump + 2*copy*SIDE + (a-1)*SIZE + plus(y,delta))
                        jump = 0
                    if not copy:
                        opposite = mul(2,b)
                        if opposite < b:
                            put(SIDE + (opposite-1)*SIZE + y)
    if bits:
        out.append(63 + (buf << (6-bits)) + (1 << (6-bits))-1)
    return bytes(out)

def main():
    out = sys.stdout.buffer
    out.write(sparse() + b"\n")
    for j in range(7):
        e = 3**j
        shifted = [plus(x,e) for x in range(SIZE)]
        out.write(" ".join(str(k * SIZE + y) for k in range(4*Q - 1)
                           for y in shifted).encode("ascii") + b"\n")

if __name__ == "__main__":
    main()
