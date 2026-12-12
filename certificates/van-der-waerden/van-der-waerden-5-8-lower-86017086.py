"""Print a 5-coloring of the integers 0 to 7 P L - 1 with no monochromatic
arithmetic progression of length K = 8, so W(5, 8) >= 7 P L + 1.

Two product constructions, one on the other.

Xu's product gives a 4-coloring of 0 to P L - 1: P is a prime, and BASE is a
2-coloring of 0 to L - 1 with no monochromatic progression of length K (the
witness of van-der-waerden-2-8-lower-11496). Integer y gets the color
c = a + 2 b, where a is 0 if y mod P is 0 or a nonzero square mod P and 1
otherwise, and b is the color of floor(y / P) in BASE. This is the coloring
of van-der-waerden-4-8-lower-12288156. A progression whose difference isn't
a multiple of P is broken by a, since no K cyclically consecutive residues
mod P have their nonzero members in one class (checked below), and one whose
difference is a multiple of P by b.

Blankenship, Cummings and Taranchuk's product (Theorem 2.1 with the prime 7,
the largest at most K) then colors 7 y + j, for j from 0 to 6, with
(c + 1 + j) mod 5. Residue class j mod 7 never gets the color j mod 5, so a
progression of 8 terms whose difference isn't a multiple of 7, which meets
every class, isn't monochromatic. One whose difference is a multiple of 7
stays in one class, where the colors are those of the 4-coloring along a
progression, renamed.

Prints the colors as digits, 7 P per line.
"""

import sys

K, P, L = 8, 1069, 11495

# The base coloring, 4 integers per hexadecimal digit
BASE = """
65ea3144d7def8a93be36a652708504e96476487f451e1fad5b7990def88ec715fa5eca3f4ec08b263adef9f34cf66053abe
16e25e0a8d7e64334c182128e6cbbf2340eb216815c723b8213d98495281e1d7407b64765a37d7bc6d66a4e08dab82105375
cea160d0ae75d941083ab620e4acd6c7bd7d8b4dc4dbc05d70f0295243379083b89c7502d09ae0589fba6ce29083065984cf
d62a0f48ed0fab940cde659f3ef6b8c9a206e5f8a6f4bf51c6e23ef6133db56bf0f145fc24dc4d2e41421c94cad8fb92a3ef
7d64518af4d97a8c5135f7be2a4ef8da9949c21413a591d921fd14787eb56de6437be23b1c57e97b28fd3b022c98eb7be7cd
33d9814eaf85b89782a35f990cd306084a39b2efc8d03ac85a0571c8ee084f661254a07875d01ed91d968df5ef1b59a93823
6ae08414dd73a858342b9d7650420ead88392b35b1ef5f62d37136f0175c3c0a5490cde420ee271d40b426b81627ee9b38a4
20c1966133f58a83d23b43eae503379967cfbdae326881b97e29bd2fd471b88fbd84cf6d5afc3c517f0937134b9050872532
b63ee4a8fbdf591462bd365ea3144d7def8a93be36a652708504e96476487f451e1fad5b7990def88ec715fa5eca3f4ec08b
263adef9f34cf66053abe16e25e0a8d7e64334c182128e6cbbf2340eb216815c723b8213d98495281e1d7407b64765a37d7b
c6d66a4e08dab82105375cea160d0ae75d941083ab620e4acd6c7bd7d8b4dc4dbc05d70f0295243379083b89c7502d09ae05
89fba6ce29083065984cfd62a0f48ed0fab940cde659f3ef6b8c9a206e5f8a6f4bf51c6e23ef6133db56bf0f145fc24dc4d2
e41421c94cad8fb92a3ef7d64518af4d97a8c5135f7be2a4ef8da9949c21413a591d921fd14787eb56de6437be23b1c57e97
b28fd3b022c98eb7be7cd33d9814eaf85b89782a35f990cd306084a39b2efc8d03ac85a0571c8ee084f661254a07875d01ed
91d968df5ef1b59a938236ae08414dd73a859342b9d7650420ead88392b35b1ef5f62d37136f0175c3c0a5490cde420ee271
d40b426b81627ee9b38a420c1966133f58a83d23b43eae503379967cfbdae326881b97e29bd2fd471b88fbd84cf6d5afc3c5
17f0937134b9050872532b63ee4a8fbdf591462bd365ea3144d7def8a93be36a652708504e96476487f451e1fad5b7990def
88ec715fa5eca3f4ec08b263adef9f34cf66053abe16e25e0a8d7e64334c182128e6cbbf2340eb216815c723b8213d984952
81e1d7407b64765a37d7bc6d66a4e08dab82105375cea160d0ae75d941083ab620e4acd6c7bd7d8b4dc4dbc05d70f0295243
379083b89c7502d09ae0589fba6ce29083065984cfd62a0f48ed0fab940cde659f3ef6b8c9a206e5f8a6f4bf51c6e23ef613
3db56bf0f145fc24dc4d2e41421c94cad8fb92a3ef7d64518af4d97a8c5135f7be2a4ef8da9949c21413a591d921fd14787e
b56de6437be23b1c57e97b28fd3b022c98eb7be7cd33d9814eaf85b89782a35f990cd306084a39b2efc8d03ac85a0571c8ee
084f661254a07875d01ed91d968df5ef1b59a938236ae08414dd73a858342b9d7650420ead88392b35b1ef5f62d37136f017
5c3c0a5490cde420ee271d40b426b81627ee9b38a420c1966133f58a83d23b43eae503379967cfbdae326881b97e29bd2fd4
71b88fbd84cf6d5afc3c517f0937134b9050872532b63ee4a8fbdf591462bd365ea3144d7def8a93be36a652708504e96476
487f451e1fad5b7990def88ec715fa5eca3f4ec08b263adef9f34cf66053abe16e25e0a8d7e64334c182128e6cbbf2340eb2
16815c723b8213d98495281e1d7407b64765a37d7bc6d66a4e08dab82105375cea160d0ae75d941083ab620e4acd6c7bd7d8
b4dc4dbc05d70f0295243379083b89c7502d09ae0589fba6ce29083065984cfd62a0f48ed0fab940cde659f3ef6b8c9a206e
5f8a6f4bf51c6e23ef6133db56bf0f145fc24dc4d2e41421c94cad8fb92a3ef7d64518af4e
"""
digits = "".join(BASE.split())
base = format(int(digits, 16), "b").zfill(4 * len(digits))[:L]
assert len(base) == L

# a for each residue mod P: 0 for 0 and the nonzero squares, 1 for the rest
a = [0] + [0 if pow(x, (P - 1) // 2, P) == 1 else 1 for x in range(1, P)]
for y in range(P):
    if len({a[(y + i) % P] for i in range(K) if (y + i) % P}) != 2:
        raise SystemExit("K consecutive residues in one class")

rows = []
for b in (0, 1):
    four = [a[r] + 2 * b for r in range(P)]
    rows.append("".join(str((c + 1 + j) % 5) for c in four for j in range(7)) + "\n")
out = sys.stdout
for c in base:
    out.write(rows[int(c)])
