"""A 20-regular graph of girth 10 on 5186846 vertices, with a cyclic group of automorphisms.

Start from the incidence graph of the split Cayley hexagon H(q), q = 19: (q+1)-regular, girth 12, on
2(q^6-1)/(q-1) = 5227320 vertices.  Points are the 1-spaces <x> of trace-zero split octonions with x^2 = 0
(Zorn's vector matrices x = [[a, v], [w, -a]], written as the 7 coordinates a, v, w), and lines are the
2-spaces <x, y> of such elements with xy = 0.  T is a collineation of order 343 with no fixed point or line.

Then delete whole orbits of <T>: 118 orbits, 40474 vertices.  The q+1 neighbours of each deleted vertex
are joined in pairs, so the graph stays (q+1)-regular.  DELETED gives one vertex of each orbit and the
partner of each of its neighbours; T carries this to the rest of the orbit.  Deleting x and joining its
neighbours p and p' shortens a path p - x - p' by 1, so a cycle of H(q) loses 1 for each deleted vertex it
passes with its two neighbours paired.  The orbits and pairings were chosen by a local search so that no
cycle drops below 10.

Numbering: points by the base-q value of their normalised coordinates, then lines by those of the two rows
of their reduced echelon basis (last row first); the vertices left are renumbered in increasing order.
Output: sparse6 on the first line, then T as an automorphism, in the format of the cage checker.
"""
import sys

import numpy as np

Q = 19
N = 343
T = np.array([0, 12, 2, 14, 13, 17, 18,
              10, 16, 4, 3, 11, 14, 3,
              9, 0, 6, 14, 5, 7, 2,
              14, 3, 5, 4, 1, 17, 18,
              11, 7, 2, 13, 13, 5, 10,
              15, 13, 17, 3, 3, 4, 1,
              7, 16, 0, 2, 15, 13, 14], dtype=np.int64).reshape(7, 7)
# vertex: partner of each neighbour, as positions in the increasing list of the vertex's neighbours
DELETED = {
    139126: (6, 14, 11, 16, 5, 4, 0, 9, 19, 7, 13, 2, 17, 10, 1, 18, 3, 12, 15, 8),
    148657: (6, 12, 8, 5, 15, 3, 0, 19, 2, 14, 11, 10, 1, 18, 9, 4, 17, 16, 13, 7),
    2695445: (8, 17, 14, 15, 16, 13, 12, 18, 0, 19, 11, 10, 6, 5, 2, 3, 4, 1, 7, 9),
    2701925: (17, 2, 1, 4, 3, 9, 8, 14, 6, 5, 19, 15, 18, 16, 7, 11, 13, 0, 12, 10),
    2737216: (17, 10, 15, 4, 3, 18, 16, 11, 13, 14, 1, 7, 19, 8, 9, 2, 6, 0, 5, 12),
    2758793: (18, 13, 8, 16, 6, 7, 4, 5, 2, 15, 14, 19, 17, 1, 10, 9, 3, 12, 0, 11),
    2771770: (1, 0, 13, 7, 9, 15, 10, 3, 14, 4, 6, 16, 19, 2, 8, 5, 11, 18, 17, 12),
    2792284: (16, 19, 7, 4, 3, 8, 15, 2, 5, 11, 14, 9, 18, 17, 10, 6, 0, 13, 12, 1),
    2819644: (9, 3, 18, 1, 7, 16, 15, 4, 12, 0, 13, 14, 8, 10, 11, 6, 5, 19, 2, 17),
    2826489: (3, 19, 14, 0, 7, 12, 17, 4, 16, 15, 11, 10, 5, 18, 2, 9, 8, 6, 13, 1),
    2853855: (15, 8, 12, 14, 9, 6, 5, 19, 1, 4, 11, 10, 2, 17, 3, 0, 18, 13, 16, 7),
    2860728: (13, 11, 6, 4, 3, 10, 2, 12, 14, 17, 5, 1, 7, 0, 8, 19, 18, 9, 16, 15),
    2874376: (19, 6, 13, 4, 3, 8, 1, 14, 5, 18, 15, 17, 16, 2, 7, 10, 12, 11, 9, 0),
    2942076: (4, 3, 9, 1, 0, 8, 11, 18, 5, 2, 16, 6, 19, 14, 13, 17, 10, 15, 7, 12),
    2962944: (5, 12, 11, 6, 13, 0, 3, 14, 16, 19, 18, 2, 1, 4, 7, 17, 8, 15, 10, 9),
    2997140: (11, 16, 8, 12, 6, 19, 4, 17, 2, 13, 14, 0, 3, 9, 10, 18, 1, 7, 15, 5),
    3003983: (5, 8, 16, 6, 13, 0, 3, 11, 1, 18, 12, 7, 10, 4, 15, 14, 2, 19, 9, 17),
    3010494: (3, 5, 7, 0, 15, 1, 16, 2, 19, 11, 17, 9, 14, 18, 12, 4, 6, 10, 13, 8),
    3010825: (13, 11, 17, 12, 16, 14, 19, 18, 15, 10, 9, 1, 3, 0, 5, 8, 4, 2, 7, 6),
    3023405: (6, 12, 5, 4, 3, 2, 0, 11, 19, 17, 13, 7, 1, 10, 15, 14, 18, 9, 16, 8),
    3024127: (15, 8, 11, 5, 6, 3, 4, 12, 1, 19, 18, 2, 7, 14, 13, 0, 17, 16, 10, 9),
    3030277: (18, 10, 7, 12, 5, 4, 13, 2, 15, 19, 1, 17, 3, 6, 16, 8, 14, 11, 0, 9),
    3030990: (18, 10, 3, 2, 17, 19, 11, 15, 16, 13, 1, 6, 14, 9, 12, 7, 8, 4, 0, 5),
    3070612: (6, 10, 18, 5, 16, 3, 0, 13, 19, 12, 1, 17, 9, 7, 15, 14, 4, 11, 2, 8),
    3071319: (7, 19, 14, 16, 15, 13, 10, 0, 12, 17, 6, 18, 8, 5, 2, 4, 3, 9, 11, 1),
    3072024: (7, 6, 15, 19, 17, 10, 1, 0, 18, 16, 5, 13, 14, 11, 12, 2, 9, 4, 8, 3),
    3085006: (9, 15, 5, 12, 8, 2, 11, 19, 4, 0, 14, 6, 3, 18, 10, 1, 17, 16, 13, 7),
    3106230: (6, 7, 18, 13, 19, 9, 0, 1, 12, 5, 16, 17, 8, 3, 15, 14, 10, 11, 2, 4),
    3207398: (1, 0, 17, 11, 6, 16, 4, 18, 15, 13, 19, 3, 14, 9, 12, 8, 5, 2, 7, 10),
    3221079: (5, 14, 18, 13, 17, 0, 10, 11, 15, 19, 6, 7, 16, 3, 1, 8, 12, 4, 2, 9),
    3227921: (3, 5, 19, 0, 14, 1, 9, 15, 11, 6, 16, 8, 17, 18, 4, 7, 10, 12, 13, 2),
    3228979: (10, 5, 6, 15, 16, 1, 2, 13, 17, 19, 0, 12, 11, 7, 18, 3, 4, 8, 14, 9),
    3255279: (12, 14, 17, 8, 10, 7, 13, 5, 3, 15, 4, 18, 0, 6, 1, 9, 19, 2, 11, 16),
    3261064: (13, 11, 18, 12, 16, 17, 14, 19, 15, 10, 9, 1, 3, 0, 6, 8, 4, 5, 2, 7),
    3263183: (10, 12, 4, 14, 2, 17, 15, 9, 11, 7, 0, 8, 1, 18, 3, 6, 19, 5, 13, 16),
    3310700: (8, 13, 5, 7, 10, 2, 9, 3, 0, 6, 4, 16, 17, 1, 18, 19, 11, 12, 14, 15),
    3344895: (9, 3, 5, 1, 8, 2, 7, 6, 4, 0, 16, 19, 13, 12, 17, 18, 10, 14, 15, 11),
    3406457: (10, 7, 12, 9, 6, 13, 4, 1, 14, 3, 0, 18, 2, 5, 8, 16, 15, 19, 11, 17),
    3479278: (13, 5, 10, 15, 12, 1, 14, 18, 17, 19, 2, 16, 4, 0, 6, 3, 11, 8, 7, 9),
    3479548: (16, 10, 7, 18, 14, 12, 13, 2, 9, 8, 1, 19, 5, 6, 4, 17, 0, 15, 3, 11),
    3536055: (8, 10, 17, 5, 11, 3, 15, 16, 0, 18, 1, 4, 13, 12, 19, 6, 7, 2, 9, 14),
    3556227: (14, 13, 16, 12, 19, 9, 17, 11, 10, 5, 8, 7, 3, 1, 0, 18, 2, 6, 15, 4),
    3583586: (1, 0, 10, 17, 13, 15, 11, 9, 14, 7, 2, 6, 16, 4, 8, 5, 12, 3, 19, 18),
    3638299: (5, 4, 12, 8, 1, 0, 9, 18, 3, 6, 11, 10, 2, 16, 17, 19, 13, 14, 7, 15),
    3654952: (14, 16, 11, 9, 8, 10, 13, 19, 4, 3, 5, 2, 18, 6, 0, 17, 1, 15, 12, 7),
    3672129: (6, 4, 5, 17, 1, 2, 0, 19, 13, 12, 16, 18, 9, 8, 15, 14, 10, 3, 11, 7),
    3678978: (16, 19, 4, 5, 2, 3, 14, 11, 12, 17, 18, 7, 8, 15, 6, 13, 0, 9, 10, 1),
    3692669: (9, 5, 10, 14, 13, 1, 12, 16, 19, 0, 2, 17, 6, 4, 3, 18, 7, 11, 15, 8),
    3706335: (16, 19, 5, 14, 13, 2, 18, 10, 9, 8, 7, 15, 17, 4, 3, 11, 0, 12, 6, 1),
    3713176: (8, 19, 15, 18, 6, 9, 4, 11, 0, 5, 13, 7, 17, 10, 16, 2, 14, 12, 3, 1),
    3726864: (11, 4, 18, 19, 1, 16, 12, 14, 13, 10, 9, 0, 6, 8, 7, 17, 5, 15, 2, 3),
    3744866: (11, 12, 7, 4, 3, 10, 9, 2, 17, 6, 5, 0, 1, 16, 19, 18, 13, 8, 15, 14),
    3774745: (10, 2, 1, 6, 17, 16, 3, 14, 15, 19, 0, 18, 13, 12, 7, 8, 5, 4, 11, 9),
    3785915: (1, 0, 11, 17, 15, 8, 13, 12, 5, 19, 16, 2, 7, 6, 18, 4, 10, 3, 14, 9),
    3802805: (14, 11, 6, 10, 13, 19, 2, 8, 7, 16, 3, 1, 18, 4, 0, 17, 9, 15, 12, 5),
    3809697: (3, 12, 6, 0, 8, 15, 2, 13, 4, 11, 16, 9, 1, 7, 17, 5, 10, 14, 19, 18),
    3887787: (15, 4, 3, 2, 1, 8, 9, 10, 5, 6, 7, 12, 11, 16, 19, 0, 13, 18, 17, 14),
    3904346: (9, 4, 5, 8, 1, 2, 19, 13, 3, 0, 11, 10, 15, 7, 18, 12, 17, 16, 14, 6),
    3908313: (4, 11, 10, 9, 0, 18, 12, 14, 16, 3, 2, 1, 6, 19, 7, 17, 8, 15, 5, 13),
    3921999: (3, 17, 9, 0, 14, 7, 12, 5, 11, 2, 15, 8, 6, 19, 4, 10, 18, 1, 16, 13),
    3924862: (5, 15, 7, 17, 14, 0, 11, 2, 18, 10, 9, 6, 19, 16, 4, 1, 13, 3, 8, 12),
    3945022: (6, 16, 9, 8, 12, 14, 0, 15, 3, 2, 19, 18, 4, 17, 5, 7, 1, 13, 11, 10),
    3949025: (6, 2, 1, 13, 8, 11, 0, 18, 4, 19, 15, 5, 14, 3, 12, 10, 17, 16, 7, 9),
    3965542: (7, 13, 19, 8, 12, 18, 15, 0, 3, 11, 16, 9, 4, 1, 17, 6, 10, 14, 5, 2),
    3972371: (16, 6, 12, 4, 3, 10, 1, 13, 15, 11, 5, 9, 2, 7, 18, 8, 0, 19, 14, 17),
    3989666: (13, 15, 9, 8, 17, 12, 10, 18, 3, 2, 6, 16, 5, 0, 19, 1, 11, 4, 7, 14),
    4020254: (9, 18, 13, 5, 6, 3, 4, 8, 7, 0, 15, 14, 17, 2, 11, 10, 19, 12, 1, 16),
    4054450: (12, 7, 17, 8, 16, 14, 18, 1, 3, 10, 9, 19, 0, 15, 5, 13, 4, 2, 6, 11),
    4060550: (8, 5, 10, 14, 15, 1, 18, 16, 0, 19, 2, 12, 11, 17, 3, 4, 7, 13, 6, 9),
    4067784: (16, 6, 9, 14, 15, 19, 1, 18, 13, 2, 12, 17, 10, 8, 3, 4, 0, 11, 7, 5),
    4095137: (5, 10, 13, 15, 12, 0, 19, 16, 11, 14, 1, 8, 4, 2, 9, 3, 7, 18, 17, 6),
    4146282: (19, 11, 16, 13, 9, 12, 14, 18, 15, 4, 17, 1, 5, 3, 6, 8, 2, 10, 7, 0),
    4149850: (8, 4, 15, 18, 1, 10, 16, 13, 0, 14, 5, 12, 11, 7, 9, 2, 6, 19, 3, 17),
    4197373: (7, 14, 12, 9, 11, 15, 8, 0, 6, 3, 19, 4, 2, 16, 1, 5, 13, 18, 17, 10),
    4222651: (8, 17, 16, 14, 5, 4, 18, 19, 0, 15, 13, 12, 11, 10, 3, 9, 2, 1, 6, 7),
    4254995: (17, 15, 7, 4, 3, 19, 12, 2, 18, 13, 16, 14, 6, 9, 11, 1, 10, 0, 8, 5),
    4261847: (2, 3, 0, 1, 16, 7, 12, 5, 11, 17, 14, 8, 6, 18, 10, 19, 4, 9, 13, 15),
    4279461: (19, 6, 16, 11, 7, 17, 1, 4, 15, 14, 18, 3, 13, 12, 9, 8, 2, 5, 10, 0),
    4326967: (8, 17, 3, 2, 18, 9, 11, 15, 0, 5, 19, 6, 13, 12, 16, 7, 14, 1, 4, 10),
    4336355: (14, 10, 4, 18, 2, 19, 16, 9, 13, 7, 1, 17, 15, 8, 0, 12, 6, 11, 3, 5),
    4361178: (12, 18, 7, 4, 3, 16, 14, 2, 10, 19, 8, 17, 0, 15, 6, 13, 5, 11, 1, 9),
    4388528: (17, 13, 19, 12, 10, 9, 8, 11, 6, 5, 4, 7, 3, 1, 15, 14, 18, 0, 16, 2),
    4422731: (8, 9, 11, 17, 18, 13, 14, 10, 0, 1, 7, 2, 16, 5, 6, 19, 12, 3, 4, 15),
    4441481: (3, 2, 1, 0, 5, 4, 12, 9, 14, 7, 17, 19, 6, 18, 8, 16, 15, 10, 13, 11),
    4483943: (1, 0, 18, 11, 15, 16, 17, 14, 13, 19, 12, 3, 10, 8, 7, 4, 5, 6, 2, 9),
    4531816: (3, 6, 13, 0, 19, 14, 1, 15, 18, 12, 17, 16, 9, 2, 5, 7, 11, 10, 8, 4),
    4586179: (7, 6, 10, 14, 18, 13, 1, 0, 11, 15, 2, 8, 16, 5, 3, 9, 12, 19, 4, 17),
    4593013: (15, 8, 18, 4, 3, 19, 11, 16, 1, 17, 14, 6, 13, 12, 10, 0, 7, 9, 2, 5),
    4629033: (12, 6, 9, 13, 7, 14, 1, 4, 15, 2, 18, 16, 0, 3, 5, 8, 11, 19, 10, 17),
    4640895: (14, 19, 5, 16, 17, 2, 15, 9, 10, 7, 8, 13, 18, 11, 0, 6, 3, 4, 12, 1),
    4656407: (1, 0, 12, 13, 6, 19, 4, 16, 15, 14, 17, 18, 2, 3, 9, 8, 7, 10, 11, 5),
    4681938: (7, 17, 3, 2, 11, 16, 15, 0, 14, 12, 13, 4, 9, 10, 8, 6, 5, 1, 19, 18),
    4695615: (19, 6, 16, 14, 17, 11, 1, 15, 12, 10, 9, 5, 8, 18, 3, 7, 2, 4, 13, 0),
    4704279: (19, 13, 9, 4, 3, 18, 11, 15, 16, 2, 14, 6, 17, 1, 10, 7, 8, 12, 5, 0),
    4717236: (7, 16, 11, 17, 8, 15, 12, 0, 4, 19, 13, 2, 6, 10, 18, 5, 1, 3, 14, 9),
    4751431: (13, 6, 19, 17, 18, 11, 1, 14, 15, 10, 9, 5, 16, 0, 7, 8, 12, 3, 4, 2),
    4756808: (4, 5, 6, 18, 0, 1, 2, 9, 12, 7, 16, 15, 8, 14, 13, 11, 10, 19, 3, 17),
    4777328: (5, 9, 4, 7, 2, 0, 8, 3, 6, 1, 11, 10, 13, 12, 17, 19, 18, 14, 16, 15),
    4811524: (14, 6, 11, 18, 15, 9, 1, 16, 13, 5, 19, 2, 17, 8, 0, 4, 7, 12, 3, 10),
    4825219: (6, 5, 9, 7, 16, 1, 0, 3, 13, 2, 17, 12, 11, 8, 15, 14, 4, 10, 19, 18),
    4838511: (15, 16, 9, 5, 11, 3, 8, 19, 6, 2, 17, 4, 18, 14, 13, 0, 1, 10, 12, 7),
    4852220: (5, 18, 13, 6, 15, 0, 3, 10, 19, 17, 7, 16, 14, 2, 12, 4, 11, 9, 1, 8),
    4900096: (16, 7, 10, 13, 14, 15, 11, 1, 18, 19, 2, 6, 17, 3, 4, 5, 0, 12, 8, 9),
    4906927: (11, 19, 15, 4, 3, 7, 10, 5, 13, 14, 6, 0, 16, 8, 9, 2, 12, 18, 17, 1),
    4935386: (12, 4, 18, 11, 1, 14, 15, 8, 7, 16, 13, 3, 0, 10, 5, 6, 9, 19, 2, 17),
    4984030: (2, 3, 0, 1, 15, 11, 9, 14, 17, 6, 12, 5, 10, 18, 7, 4, 19, 8, 13, 16),
    4991606: (19, 17, 10, 18, 12, 16, 8, 9, 6, 7, 2, 15, 4, 14, 13, 11, 5, 1, 3, 0),
    5023601: (13, 4, 19, 9, 1, 11, 15, 14, 10, 3, 8, 5, 17, 0, 7, 6, 18, 12, 16, 2),
    5029700: (5, 16, 7, 18, 15, 0, 17, 2, 10, 19, 8, 14, 13, 12, 11, 4, 1, 6, 3, 9),
    5038756: (3, 7, 11, 0, 18, 16, 14, 1, 13, 17, 12, 2, 10, 8, 6, 19, 5, 9, 4, 15),
    5043380: (17, 8, 4, 5, 2, 3, 15, 12, 1, 19, 16, 13, 7, 11, 18, 6, 10, 0, 14, 9),
    5044851: (2, 19, 0, 4, 3, 17, 15, 10, 12, 14, 7, 18, 8, 16, 9, 6, 13, 5, 11, 1),
    5072221: (14, 4, 3, 2, 1, 18, 12, 19, 9, 8, 11, 10, 6, 16, 0, 17, 13, 15, 5, 7),
    5105325: (16, 10, 11, 5, 14, 3, 8, 17, 6, 13, 1, 2, 18, 9, 4, 19, 0, 7, 12, 15),
    5119771: (2, 17, 0, 11, 19, 13, 12, 16, 18, 10, 9, 3, 6, 5, 15, 14, 7, 1, 8, 4),
    5131927: (1, 0, 7, 11, 9, 8, 14, 2, 5, 4, 13, 3, 16, 10, 6, 19, 12, 18, 17, 15),
    5159291: (8, 18, 17, 15, 11, 19, 12, 13, 0, 16, 14, 4, 6, 7, 10, 3, 9, 2, 1, 5),
    5193492: (11, 15, 8, 5, 17, 3, 10, 12, 2, 18, 6, 0, 7, 16, 19, 1, 13, 4, 9, 14),
}

INV = np.array([0] + [pow(i, -1, Q) for i in range(1, Q)], dtype=np.int64)
POW = Q ** np.arange(6, -1, -1, dtype=np.int64)


def key(x):
    return x @ POW


def normalise(x):
    """scale each row so that its first nonzero coordinate is 1"""
    lead = np.argmax(x != 0, axis=1)
    return x * INV[x[np.arange(len(x)), lead]][:, None] % Q


def points():
    """all null trace-zero octonions up to scalars, by increasing key"""
    rows = [(np.arange(Q ** (6 - lead)), lead) for lead in range(6, -1, -1)]
    out = []
    for numbers, lead in rows:
        for part in np.array_split(numbers, 1 + len(numbers) // 4000000):
            x = np.zeros((len(part), 7), dtype=np.int64)
            x[:, lead] = 1
            for i in range(lead + 1, 7):
                x[:, i] = part // Q ** (6 - i) % Q
            out.append(x[(x[:, 0] ** 2 + (x[:, 1:4] * x[:, 4:7]).sum(axis=1)) % Q == 0])
    return np.concatenate(out)


def planes(x):
    """reduced echelon bases of the 3-spaces {y : trace y = 0, xy = 0}, which are the trace-zero parts of xO"""
    n = len(x)
    a, v, w = x[:, 0], x[:, 1:4], x[:, 4:7]
    m = np.zeros((n, 8, 8), dtype=np.int64)          # rows x e_j; columns trace, a, v, w
    zero = np.zeros(n, dtype=np.int64)
    # x [[1,0],[0,0]] = [[a,0],[w,0]] and x [[0,0],[0,1]] = [[0,v],[0,-a]]
    m[:, 0, 0], m[:, 0, 1], m[:, 0, 5:8] = a, a, w
    m[:, 1, 0], m[:, 1, 2:5] = -a, v
    for j in range(3):
        i, k = (j + 1) % 3, (j + 2) % 3
        # x [[0,e_j],[0,0]] = [[0, a e_j], [v x e_j, w_j]]
        m[:, 2 + j, 0], m[:, 2 + j, 2 + j] = w[:, j], a
        m[:, 2 + j, 5 + i], m[:, 2 + j, 5 + k] = v[:, k], -v[:, i]
        # x [[0,0],[e_j,0]] = [[v_j, -(w x e_j)], [-a e_j, 0]]
        m[:, 5 + j, 0], m[:, 5 + j, 1], m[:, 5 + j, 5 + j] = v[:, j], v[:, j], -a
        m[:, 5 + j, 2 + i], m[:, 5 + j, 2 + k] = -w[:, k], w[:, i]
    m %= Q
    # eliminate; the row with its pivot in the trace column is dropped, and the other three are trace zero
    rank = zero.copy()
    everyone = np.arange(n)
    for col in range(8):
        below = (m[:, :, col] != 0) & (np.arange(8)[None, :] >= rank[:, None])
        has = below.any(axis=1)
        rows = everyone[has]
        piv, r = np.argmax(below[has], axis=1), rank[has]
        pr = m[rows, piv].copy()
        m[rows, piv] = m[rows, r]
        pr = pr * INV[pr[:, col]][:, None] % Q
        m[rows, r] = 0
        m[rows] = (m[rows] - m[rows, :, col][:, :, None] * pr[:, None, :]) % Q
        m[rows, r] = pr
        rank[rows] += 1
    assert np.all(rank == 4) and np.all(m[:, 0, 0] == 1) and not m[:, 1:, 0].any()
    return m[:, 1:4, 1:]


def lines(x):
    """all lines, as (row1, row2) of their reduced echelon bases; row2 is the point of least key"""
    first, second = [], []
    for part in np.array_split(x, 1 + len(x) // 300000):
        b = planes(part)
        lead, pivots = np.argmax(part != 0, axis=1), np.argmax(b != 0, axis=2)
        for s in range(Q):
            sel = lead == pivots[:, 1]
            first.append((b[sel, 0] + s * b[sel, 2]) % Q)
            second.append(part[sel])
            sel = lead == pivots[:, 2]
            first.append((b[sel, 0] + s * b[sel, 1]) % Q)
            second.append(part[sel])
        first.append(b[sel, 1])
        second.append(part[sel])
    first, second = np.concatenate(first), np.concatenate(second)
    names = key(second) * Q**7 + key(first)
    order = np.argsort(names)
    return first[order], second[order], names[order]


def line_name(x, y):
    """the name of the line through distinct points x, y"""
    everyone = np.arange(len(x))
    lx, ly = np.argmax(x != 0, axis=1), np.argmax(y != 0, axis=1)
    swap = lx > ly
    x, y = np.where(swap[:, None], y, x), np.where(swap[:, None], x, y)
    same = lx == ly
    y = np.where(same[:, None], (y - x) % Q, y)
    y = normalise(y)
    x = (x - x[everyone, np.argmax(y != 0, axis=1)][:, None] * y) % Q
    return key(y) * Q**7 + key(x)


def find(names, wanted):
    at = np.searchsorted(names, wanted)
    assert np.array_equal(names[at], wanted)
    return at


def sparse6(n, u, v):
    """u < v: the ends of the edges; yields the line in pieces"""
    k = max(1, (n - 1).bit_length())
    names = np.sort(v * n + u)
    hi, lo = names // n, names % n
    del names
    prev = np.concatenate([[0], hi[:-1]])
    jump = hi > prev + 1
    at = np.arange(len(hi)) + np.cumsum(jump)
    tokens = np.empty(len(hi) + int(jump.sum()), dtype=np.int64)
    tokens[at] = lo | ((hi == prev + 1).astype(np.int64) << k)
    tokens[at[jump] - 1] = hi[jump] | (1 << k)
    del hi, lo, prev, jump, at
    yield bytes([58, 126, 126] + [63 + (n >> s & 63) for s in (30, 24, 18, 12, 6, 0)])
    weights = np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
    step = 6 * 500000
    for i in range(0, len(tokens), step):
        bits = (tokens[i:i + step, None] >> np.arange(k, -1, -1) & 1).astype(np.uint8).ravel()
        bits = np.concatenate([bits, np.ones(-len(bits) % 6, dtype=np.uint8)])
        yield (bits.reshape(-1, 6) @ weights + 63).astype(np.uint8).tobytes()
    yield b"\n"


def build():
    pts = points()
    names = key(pts)
    count = len(pts)
    assert count == (Q**6 - 1) // (Q - 1) and np.all(np.diff(names) > 0)
    row1, row2, line_names = lines(pts)
    assert len(line_names) == count and np.all(np.diff(line_names) > 0)
    # the points on each line: row2, and row1 + t row2
    on = np.empty((count, Q + 1), dtype=np.int64)
    on[:, 0] = find(names, key(row2))
    for t in range(Q):
        on[:, t + 1] = find(names, key((row1 + t * row2) % Q))
    # T on points and on lines
    move = np.empty(2 * count, dtype=np.int64)
    move[:count] = find(names, key(normalise(pts @ T.T % Q)))
    move[count:] = count + find(line_names, line_name(normalise(row1 @ T.T % Q), normalise(row2 @ T.T % Q)))
    return count, on, move


def main():
    count, on, move = build()
    through = np.argsort(on.ravel(), kind="stable") // (Q + 1)          # the lines on each point, increasing
    keep = np.ones(2 * count, dtype=bool)
    new = []
    for vertex, partner in DELETED.items():
        if vertex < count:
            around = count + through[vertex * (Q + 1):(vertex + 1) * (Q + 1)]
        else:
            around = np.sort(on[vertex - count])
        assert len(partner) == Q + 1 and all(partner[j] == i != j for i, j in enumerate(partner))
        pairs = np.array([(around[i], around[j]) for i, j in enumerate(partner) if i < j])
        x = vertex
        for _ in range(N):
            assert keep[x]
            keep[x] = False
            new.append(pairs)
            x, pairs = move[x], move[pairs]
        assert x == vertex
    del through
    u = on.ravel()
    v = np.repeat(np.arange(count, 2 * count), Q + 1)
    old = keep[u] & keep[v]
    new = np.concatenate(new)
    assert keep[new].all()
    number = np.cumsum(keep) - 1
    n = int(keep.sum())
    u, v = number[np.concatenate([u[old], new[:, 0]])], number[np.concatenate([v[old], new[:, 1]])]
    assert len(u) == n * (Q + 1) // 2 and n == 5186846
    out = sys.stdout.buffer
    for piece in sparse6(n, np.minimum(u, v), np.maximum(u, v)):
        out.write(piece)
    out.write(" ".join(map(str, number[move[keep]].tolist())).encode() + b"\n")


if __name__ == "__main__":
    main()
