"""Print a 6-coloring of 0 to 80458 * 11495 + 14 = 924,864,724 with no monochromatic
8-term arithmetic progression, witnessing W(6, 8) >= 924,864,726.

Author: Shlok Bendkule (ORCID 0009-0004-8376-4387)
Construction: Outer BCT(p = 7, +1 slack) applied to W(5, 8) >= 132,123,533 (inner BCT p = 7
with +2 slack on zipped-Legendre Xu q = 1642 = 2 * 821 over van-der-waerden-2-8-lower-11496).
Composite modulus is q = 49 * 1642 = 80458, total length 80458 * 11495 + 15 = 924,864,725.
"""
import sys

K, P, Q0, Q, L = 8, 821, 1642, 80458, 11495
OMIT7_5 = (0, 1, 2, 3, 4, 0, 1)
P7_5 = tuple(tuple(c for c in range(5) if c != OMIT7_5[u]) for u in range(7))
OMIT7_6 = (0, 1, 2, 3, 4, 5, 0)
P7_6 = tuple(tuple(c for c in range(6) if c != OMIT7_6[u]) for u in range(7))
BASE_HEX = """
65ea3144d7def8a93be36a652708504e96476487f451e1fad5b7990def88ec71
5fa5eca3f4ec08b263adef9f34cf66053abe16e25e0a8d7e64334c182128e6cb
bf2340eb216815c723b8213d98495281e1d7407b64765a37d7bc6d66a4e08dab
82105375cea160d0ae75d941083ab620e4acd6c7bd7d8b4dc4dbc05d70f02952
43379083b89c7502d09ae0589fba6ce29083065984cfd62a0f48ed0fab940cde
659f3ef6b8c9a206e5f8a6f4bf51c6e23ef6133db56bf0f145fc24dc4d2e4142
1c94cad8fb92a3ef7d64518af4d97a8c5135f7be2a4ef8da9949c21413a591d9
21fd14787eb56de6437be23b1c57e97b28fd3b022c98eb7be7cd33d9814eaf85
b89782a35f990cd306084a39b2efc8d03ac85a0571c8ee084f661254a07875d0
1ed91d968df5ef1b59a938236ae08414dd73a858342b9d7650420ead88392b35
b1ef5f62d37136f0175c3c0a5490cde420ee271d40b426b81627ee9b38a420c1
966133f58a83d23b43eae503379967cfbdae326881b97e29bd2fd471b88fbd84
cf6d5afc3c517f0937134b9050872532b63ee4a8fbdf591462bd365ea3144d7d
ef8a93be36a652708504e96476487f451e1fad5b7990def88ec715fa5eca3f4e
c08b263adef9f34cf66053abe16e25e0a8d7e64334c182128e6cbbf2340eb216
815c723b8213d98495281e1d7407b64765a37d7bc6d66a4e08dab82105375cea
160d0ae75d941083ab620e4acd6c7bd7d8b4dc4dbc05d70f0295243379083b89
c7502d09ae0589fba6ce29083065984cfd62a0f48ed0fab940cde659f3ef6b8c
9a206e5f8a6f4bf51c6e23ef6133db56bf0f145fc24dc4d2e41421c94cad8fb9
2a3ef7d64518af4d97a8c5135f7be2a4ef8da9949c21413a591d921fd14787eb
56de6437be23b1c57e97b28fd3b022c98eb7be7cd33d9814eaf85b89782a35f9
90cd306084a39b2efc8d03ac85a0571c8ee084f661254a07875d01ed91d968df
5ef1b59a938236ae08414dd73a859342b9d7650420ead88392b35b1ef5f62d37
136f0175c3c0a5490cde420ee271d40b426b81627ee9b38a420c1966133f58a8
3d23b43eae503379967cfbdae326881b97e29bd2fd471b88fbd84cf6d5afc3c5
17f0937134b9050872532b63ee4a8fbdf591462bd365ea3144d7def8a93be36a
652708504e96476487f451e1fad5b7990def88ec715fa5eca3f4ec08b263adef
9f34cf66053abe16e25e0a8d7e64334c182128e6cbbf2340eb216815c723b821
3d98495281e1d7407b64765a37d7bc6d66a4e08dab82105375cea160d0ae75d9
41083ab620e4acd6c7bd7d8b4dc4dbc05d70f0295243379083b89c7502d09ae0
589fba6ce29083065984cfd62a0f48ed0fab940cde659f3ef6b8c9a206e5f8a6
f4bf51c6e23ef6133db56bf0f145fc24dc4d2e41421c94cad8fb92a3ef7d6451
8af4d97a8c5135f7be2a4ef8da9949c21413a591d921fd14787eb56de6437be2
3b1c57e97b28fd3b022c98eb7be7cd33d9814eaf85b89782a35f990cd306084a
39b2efc8d03ac85a0571c8ee084f661254a07875d01ed91d968df5ef1b59a938
236ae08414dd73a858342b9d7650420ead88392b35b1ef5f62d37136f0175c3c
0a5490cde420ee271d40b426b81627ee9b38a420c1966133f58a83d23b43eae5
03379967cfbdae326881b97e29bd2fd471b88fbd84cf6d5afc3c517f0937134b
9050872532b63ee4a8fbdf591462bd365ea3144d7def8a93be36a652708504e9
6476487f451e1fad5b7990def88ec715fa5eca3f4ec08b263adef9f34cf66053
abe16e25e0a8d7e64334c182128e6cbbf2340eb216815c723b8213d98495281e
1d7407b64765a37d7bc6d66a4e08dab82105375cea160d0ae75d941083ab620e
4acd6c7bd7d8b4dc4dbc05d70f0295243379083b89c7502d09ae0589fba6ce29
083065984cfd62a0f48ed0fab940cde659f3ef6b8c9a206e5f8a6f4bf51c6e23
ef6133db56bf0f145fc24dc4d2e41421c94cad8fb92a3ef7d64518af4e
""".replace("\n", "").strip()

def main():
    qr = [0] * P
    for x in range(1, (P - 1) // 2 + 1):
        qr[(x * x) % P] = 1
    chi = [(v & 1) ^ (0 if (v % P) == 0 else qr[v % P]) for v in range(Q0)]
    r0_chars, r1_chars = [], []
    for j in range(Q):
        u1 = j % 7
        y1 = j // 7
        u2 = y1 % 7
        v = y1 // 7
        bi = 2 if chi[v] else 0
        c5_0, c5_1 = P7_5[u2][bi], P7_5[u2][bi + 1]
        r0_chars.append(str(P7_6[u1][c5_0]))
        r1_chars.append(str(P7_6[u1][c5_1]))
    row0 = "".join(r0_chars) + "\n"
    row1 = "".join(r1_chars) + "\n"
    tail = "".join(str(P7_6[u1][0]) for u1 in range(7)) + "".join(str(P7_6[u1][1]) for u1 in range(7)) + "0\n"
    bits = []
    for ch in BASE_HEX:
        v = int(ch, 16)
        bits.extend(((v >> 3) & 1, (v >> 2) & 1, (v >> 1) & 1, v & 1))
    out = sys.stdout.write
    for z in range(L):
        out(row1 if bits[z] else row0)
    out(tail)

if __name__ == "__main__":
    main()
