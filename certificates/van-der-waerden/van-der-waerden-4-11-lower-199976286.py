"""Print a 4-coloring of the integers 0 to P T - 1 with no monochromatic
arithmetic progression of length K = 11, so W(4, 11) >= P T + 1.

Xu's product construction on part of a base coloring: P is a prime, and BASE
is the first 11195 of the 193941 integers of the 2-coloring of
van-der-waerden-2-11-lower-193942, which has no monochromatic progression
of length K (so neither has a part of it). Integer x gets the color a + 2 b,
where a is 0 if x mod P is 0 or a nonzero square mod P and 1 otherwise, and b
is the color of floor(x / P) in BASE.

A progression whose difference d isn't a multiple of P has residues mod P
y d, (y + 1) d, ..., (y + K - 1) d for some y, and multiplying by d keeps or
swaps the two classes of nonzero residues, so it's monochromatic only if the
nonzero residues among y to y + K - 1 are in one class. For this P, no K
cyclically consecutive residues are (checked below). A progression whose
difference is a multiple of P has one residue, and floor(x / P) runs along a
progression in BASE, so b isn't constant.

T is the largest number of base integers for which the output, one line of
P colors for each, stays within the 200 MB that the checker reads.
"""

import sys

K, P, Q, M, T = 11, 17863, 11, 0, 11195

# The base coloring, 4 integers per hexadecimal digit
BASE = """
51641e5325ca41793a50d6fe47251cf03cfa5026855fd89f03482b5060d2996738d7c9eb50236f4ba70401ddd1f2e498677d
52b67aa810624a67957ae1a51e1d6de6d54c82a0cfbc05363e780ec943bcae18721337208095d031c97e8f52b5f74b5c1895
452fb90a0cfbaae735620b2a06fe1e0df4101cafce25ae45218a25804ed5cf4f944407d2e23bfa37c289e8d276116c5f799e
5df672cac7b1176ca9c7be9a61f6587a207938087b73a376e551c572786093b00ccbb39d417be905c91d52ad459235e3f045
47152b89e9a423af3292dcbdafeacb086c010e2b63f86eff621bdcda649b33d18816313624c2ebd9c28b2a01ee8b12503b21
f2ee2f41b666069a8114828843cdb0565302621dd53adf7b7da9c9af6c59c26ba3e19ff2d57e1c0a65304f9204c808e5e19f
50819c4f097f87fe9709bc7060095b97eea5870ca99fa1bf4b719d1f04b248be7e2208b069b723f35de94879fb6d191eda51
0161c610087f08a21b37b53da92227c686b9a87cb5d403205de99aa16611c7a52091153beb914345f03b2d508b3d8c630351
071921117efcf6e0deb4fb467e7dfacc786be52e9592f884aedddfaad2b866f31fc7726576de3aa91a38ddf65ede8cc85f6a
31ed94d6c1eb5e42a0bc3c299535e6e2704e6d753d5a2f13c62a9eb881e4836fb3e86aea76209f9af7f8317a503668e82e24
d93bce8e6edc4365bc4b5e4e765fe0bfa3347416f72bf2b31639c685fc23151f5079326a5b7a3481c4502caec0c849b94990
aea5c2f0afcc5b9655b4967b5aadfb389e60b19c9c2a850459ce35c223ab1b543837568ce46b6653c7b236a6db548b31b1cc
1133f624f187479c36e40cddf31c9ccbb54926a4ec870d664a7633a544f8f549ca8eef14e31977d7aaf1b19cbe61b8c812a9
4865b49565897302bc2f16a2bd9b589b7b3f22b2fd771fb4e8496a6cd87d41d5cef017a718e5ccac0ac425f474ce80be0164
63614b70964f712263a308d936e2fa3a64fd685cf8042981bee46a2a7a0c824fb61fb8a1aae70dc2e950d452637c6e2614d5
9af0f0beaf614a1f2535921cea417b33a121641138e9daa8e124566c4701cc2678ad2a811122b7b82d95a2d60a7873281060
674834a13e2430205dded9c7dd4fce7390cbbd52c8fc174f5d8a08d5ddbed6871de65ea99a117ecff514b07a98a7a706eeda
90d484c9eebbc07bfde71e5fdd6921d9d248187b5a114c0ec49a7cbbeee060bb6cb7c1d19c4b409e819ab3c796a205895bfe
7c709bc5a007805bc3719fbd419e163bfb37ed837cd66bf1e0552c019e0e8a6f1972429b1a90484128d511ee6fcd657c930f
7bafb5dfa9a7e6649f42e22c1ec8fd6dcba21feacbaf190a2f36e4dce5fb9d0cc9b6693109ee4022780e4ae3dff27bcb2a02
90b12dacc28ef69a1b8ad5c7577c0e14ed9752ad51db17da085f518c8b33fc8dbe786c571d56244e8c487bf8d87ee879641e
69a0871ab245dc872b2c6411619841725de46d3a1baf04e808ee2d07f775834315237f96eb9ed76296e302b1fdf413e1e027
eacbee54c62a8833ebd882d755b9f14b4414ad43a05b1cfd15bfbec4cdec79e2b08f5b23f860e4d7f0833eafb355261251e1
d69e2855866b6e7dfaa864ad504679b62c1d111ff7c68b424efd4a1b0538c659ad3e7d4afb4fc1b90157a6fd6830fc31d6c7
60253d68d85f6b16cd61f65d174df0d66d1adf4362d79480dc6d7187e182d7ecbd5013b07e5bea57cf96b34c63941b0a57ee
485a2c7dff1117068db3cc4156a4c2abf7cedacc35428f2d70f1490c9559beaf9821fd64e0c3f89b5e21a8f3c6f6646fbfb5
17e71b40b856a5045a51f3b55d68237af9822a8c654efa6afc80f0f905f7f1a818ed28dd6f3aed3fd895185835ddfc168ee2
02e41ebb0b96c4f749d04330d104c69a9c277449ab1c20b2cf04d3c2efc363fbc2462e448d571d46c3cfb627f99a26315f4
"""
digits = "".join(BASE.split())
base = format(int(digits, 16), "b").zfill(4 * len(digits))[:T]
assert len(base) == T

# a for each residue mod P: 0 for 0 and the nonzero squares, 1 for the rest
a = [0] + [0 if pow(x, (P - 1) // 2, P) == 1 else 1 for x in range(1, P)]
for y in range(P):
    if len({a[(y + i) % P] for i in range(K) if (y + i) % P}) != 2:
        raise SystemExit("K consecutive residues in one class")

rows = []
for b in (0, 1):
    colors = [a[r] + 2 * b for r in range(P)]
    for level in range(M):
        colors = [(c + 1 + j) % (5 + level) for c in colors for j in range(Q)]
    rows.append("".join(map(str, colors)) + "\n")
out = sys.stdout
for c in base:
    out.write(rows[int(c)])
