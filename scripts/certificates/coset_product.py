"""Compact even-girth coset witnesses over small distinct projective factors."""
from math import prod
from typing import Mapping, Any

import numpy as np

from .errors import CertificateError
from .graphs import is_integer, is_prime

MAX_FIELD_ORDER = 49
MAX_STABILIZER = 120
MAX_BALL = 5_000_000
CHUNK = 32768


def require(condition, message):
    if not condition:
        raise CertificateError("coset-product-pgl2: " + message)


class ProjectiveField:
    """Projective matrices over F_p or F_p[a], a^2=b+a*c.

    Elements of the latter are encoded u+p*v for u+v*a. Matrix names are
    normalized to first nonzero entry 1, with the same encoding as coset-pgl2.
    """
    def __init__(self, spec):
        require(isinstance(spec, dict) and set(spec) in ({"p"}, {"p", "quadratic"}),
                "a field needs p and optionally quadratic: [b,c]")
        p = spec["p"]
        require(is_integer(p) and 5 <= p <= MAX_FIELD_ORDER and is_prime(p), "p must be an odd prime from 5 to 49")
        quad = spec.get("quadratic")
        if quad is not None:
            require(isinstance(quad, list) and len(quad) == 2
                    and all(is_integer(x) and 0 <= x < p for x in quad)
                    and p*p <= MAX_FIELD_ORDER, "invalid quadratic")
            b, c = quad
            require(all((z*z-c*z-b) % p for z in range(p)), "quadratic must be irreducible")
            q = p*p
        else:
            q, b, c = p, 0, 0
        self.q = q
        self.cap = q**3+q**2
        u, v = np.meshgrid(np.arange(q), np.arange(q), indexing="ij")
        a1, a2, b1, b2 = u % p, u // p, v % p, v // p
        self.add = (a1+b1) % p + p*((a2+b2) % p)
        self.mul = (a1*b1+b*a2*b2) % p + p*((a1*b2+a2*b1+c*a2*b2) % p)
        self.neg = (-np.arange(q) % p if q == p else
                    (-np.arange(q)%p) + p*((-(np.arange(q)//p))%p))
        self.inverse = np.zeros(q, dtype=np.int64)
        for i in range(1, q):
            self.inverse[i] = int(np.flatnonzero(self.mul[i] == 1)[0])
        self.square = np.zeros(q, dtype=bool)
        self.square[self.mul[np.arange(1,q),np.arange(1,q)]] = True
        keys = np.arange(self.cap)
        self.valid = keys[self.det(self.decode(keys)) != 0]
        self.valid_mask = np.zeros(self.cap, dtype=bool)
        self.valid_mask[self.valid] = True

    def decode(self, key):
        q = self.q
        hi, d = np.divmod(key, q)
        b,c = np.divmod(hi,q)
        zero = b == q
        return np.stack([np.where(zero,0,1),np.where(zero,1,b),c,d],axis=-1)

    def det(self, m):
        a,b,c,d = np.moveaxis(m,-1,0)
        return self.add[self.mul[a,d], self.neg[self.mul[b,c]]]

    def encode(self, m):
        a,b,c,d = np.moveaxis(m,-1,0)
        s = self.inverse[np.where(a != 0,a,b)]
        q = self.q
        return np.where(a != 0,self.mul[b,s]*q,q*q)*q + self.mul[c,s]*q + self.mul[d,s]

    def parse(self, m):
        require(isinstance(m,list) and len(m)==4 and all(is_integer(x) and 0 <= x < self.q for x in m),
                "invalid projective matrix")
        m = np.asarray(m, dtype=np.int64)
        require(self.det(m) != 0, "singular projective matrix")
        return int(self.encode(m))

    def times(self, x,y):
        a,b,c,d = np.moveaxis(self.decode(x),-1,0)
        e,f,g,h = np.moveaxis(self.decode(y),-1,0)
        m = np.stack([self.add[self.mul[a,e],self.mul[b,g]],self.add[self.mul[a,f],self.mul[b,h]],
                      self.add[self.mul[c,e],self.mul[d,g]],self.add[self.mul[c,f],self.mul[d,h]]],axis=-1)
        return self.encode(m)

    def inv(self,k):
        a,b,c,d = self.decode(k)
        return int(self.encode(np.array([d,self.neg[b],self.neg[c],a])))

    def signs(self,k):
        return ~self.square[self.det(self.decode(k))]

    def table(self,right):
        table=np.zeros((self.cap,len(right)),dtype=np.int32)
        for start in range(0,len(self.valid),CHUNK//4):
            keys=self.valid[start:start+CHUNK//4]
            table[keys]=self.times(keys[:,None],np.asarray(right)[None,:])
        return table

    def projection_order(self, generators):
        seen=np.zeros(self.cap,dtype=bool)
        layer=np.array([1]);seen[1]=True
        while layer.size:
            next_layer=np.unique(self.times(layer[:,None],np.asarray(generators)[None,:]).ravel())
            layer=next_layer[~seen[next_layer]]
            seen[layer]=True
        return int(np.count_nonzero(seen))


def check_product_coset(params: Mapping[str,int], value:int, cert: Mapping[str,Any]):
    data=cert["witness"].get("data")
    require(isinstance(data,dict) and {"fields","A","T","cycle"} <= set(data)
            <= {"fields","A","T","cycle","central_c2"}, "data needs fields, A, T, cycle, optional central_c2")
    fs=data["fields"]
    require(isinstance(fs,list) and 2 <= len(fs) <= 3, "need two or three projective factors")
    fields=[ProjectiveField(f) for f in fs]
    require(len({f.q for f in fields})==len(fields),"projective field orders must be distinct")
    central=data.get("central_c2",False)
    require(isinstance(central,bool),"central_c2 must be boolean")
    r=len(fields)
    caps=[f.cap for f in fields]+([2] if central else [])
    require(prod(caps)<2**63,"packed names exceed signed 64-bit range")
    identity=tuple([1]*r+([0] if central else []))

    def parse(m):
        require(isinstance(m,list) and len(m)==len(caps),"invalid product element")
        if central:
            require(is_integer(m[-1]) and m[-1] in (0,1),"central C2 coordinate must be 0 or 1")
        return tuple(f.parse(m[i]) for i,f in enumerate(fields))+((m[-1],) if central else ())

    def times(x,y):
        return tuple(int(f.times(x[i],y[i])) for i,f in enumerate(fields))+((x[-1]^y[-1],) if central else ())

    def inverse(x):
        return tuple(f.inv(x[i]) for i,f in enumerate(fields))+((x[-1],) if central else ())

    def signs(m):
        bits=[int(f.signs(m[i])) for i,f in enumerate(fields)]+([m[-1]] if central else [])
        return sum(b<<i for i,b in enumerate(bits))

    def pack(coordinates):
        result=np.asarray(coordinates[0],dtype=np.int64)
        for base,x in zip(caps[1:],coordinates[1:]):
            result=result*base+x
        return result

    def split(packed):
        coordinates=[]
        for base in reversed(caps):
            packed,x=np.divmod(packed,base)
            coordinates.append(x)
        return coordinates[::-1]

    for key in ("A","T"):
        require(isinstance(data[key],list) and 1<=len(data[key])<=20, "A and T need 1 to 20 product elements")
    A,T=[parse(m) for m in data["A"]],[parse(m) for m in data["T"]]
    H=[identity];members={identity}
    for h in H:
        for a in A:
            x=times(h,a)
            if x not in members:
                require(len(H)<MAX_STABILIZER,"stabilizer too large")
                H.append(x);members.add(x)
    require(len({h[0] for h in H})==len(H),"first projection of stabilizer must be injective")
    require(all(t not in members for t in T),"connector in H, hence a loop")

    # Full projection onto PSL or PGL in every factor. Since the PSL(2,q)
    # factors are nonabelian simple of different orders (q>=5, odd), the
    # commutator projects onto their full direct product by Goursat's lemma.
    # The remaining quotient is just the vector of determinant characters,
    # together with the optional C2 character. Enumerate that small image.
    image=[0];image_set={0};generators=A+T
    ss=[signs(m) for m in generators]
    for u in image:
        for v in ss:
            if u^v not in image_set:
                image.append(u^v);image_set.add(u^v)
    for i,f in enumerate(fields):
        expected=f.q*(f.q*f.q-1)//2*(2 if any(v & (1<<i) for v in ss) else 1)
        require(f.projection_order([m[i] for m in generators])==expected,"projection does not generate PSL or PGL")
    group_order=prod(f.q*(f.q*f.q-1)//2 for f in fields)*len(image)
    require(group_order%len(H)==0 and group_order//len(H)==value,"wrong graph order")

    # Require an explicit bipartition from a determinant or central character.
    require(any(all(not (signs(a)&(1<<i)) for a in A) and all(signs(t)&(1<<i) for t in T)
                for i in range(len(caps))), "no bipartition character")
    k,g=params["k"],params["g"]
    require(g%2==0 and 4<=g<=16,"needs even girth 4 to 16")
    # Right coset naming: minimize the first coordinate, which uniquely
    # determines h by injectivity; use this h in the remaining coordinates.
    h_tables=[f.table([h[i] for h in H]) for i,f in enumerate(fields)]
    choice=np.argmin(h_tables[0],axis=1)
    first=h_tables[0][np.arange(caps[0]),choice]
    cent=np.array([h[-1] for h in H]) if central else None

    def canon(coordinates):
        pick=choice[coordinates[0]]
        result=[first[coordinates[0]]]+[h_tables[i][coordinates[i],pick] for i in range(1,r)]
        if central:
            result.append(coordinates[-1]^cent[pick])
        return pack(result)

    S={}
    for h in H:
        for t in T:
            s=times(h,t)
            S[int(canon(s))]=s
    require(len(S)==k and int(canon(identity)) not in S,"wrong degree or loop")
    require(all(int(canon(inverse(s))) in S for s in S.values()),"neighbor set not inverse-closed")
    steps=list(S.values())
    step_tables=[f.table([s[i] for s in steps]) for i,f in enumerate(fields)]
    step_cent=np.array([s[-1] for s in steps]) if central else None

    def neighbors(vertices):
        a=split(vertices)
        products=[step_tables[i][a[i],:] for i in range(r)]
        if central:
            products.append(a[-1][:,None]^step_cent)
        return canon(products)

    root=int(canon(identity))
    prev=np.zeros(0,dtype=np.int64);layer=np.array([root],dtype=np.int64);total=1
    # Vertex transitivity reduces all cycles to a root cycle. In this
    # bipartite graph, a repeated neighbor after removing parent edges
    # detects a cycle of even length at most 2d+2.
    for distance in range(g//2-1):
        require(total+len(layer)*k<=MAX_BALL,"ball exceeds checker limit")
        parts=[];parents=0
        for start in range(0,len(layer),CHUNK):
            nbr=neighbors(layer[start:start+CHUNK]).ravel()
            if prev.size:
                ix=np.searchsorted(prev,nbr)
                known=(ix<prev.size)&(prev[np.minimum(ix,prev.size-1)]==nbr)
                parents+=int(np.count_nonzero(known))
                nbr=nbr[~known]
            parts.append(nbr)
        require(distance==0 or parents==len(layer),"short cycle: multiple parents")
        following=np.concatenate(parts)
        following.sort()
        require(not np.any(following[1:]==following[:-1]),"short cycle: repeated neighbor")
        total+=len(following)
        prev,layer=layer,following
    # The ball establishes girth >= g. Require a simple cycle of length g
    # using packed matrix names, checked in the same graph, not another graph.
    cycle=data["cycle"]
    require(isinstance(cycle,list) and len(cycle)==g and all(is_integer(x) and 0<=x<prod(caps) for x in cycle),
            "cycle must contain g valid packed names")
    coordinates=split(np.array(cycle,dtype=np.int64))
    require(all(np.all(f.valid_mask[coordinates[i]]) for i,f in enumerate(fields)),"cycle has singular matrix")
    require(all(signs(tuple(x)) in image_set for x in zip(*coordinates)),"cycle outside group")
    names=canon(coordinates)
    require(len(np.unique(names))==g,"cycle repeats a coset")
    require(np.all(np.any(neighbors(names)==np.roll(names,-1)[:,None],axis=1)),"cycle has a nonedge")
