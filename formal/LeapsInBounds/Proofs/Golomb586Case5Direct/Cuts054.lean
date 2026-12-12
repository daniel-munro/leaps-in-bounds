/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank044
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank085
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank086
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank124
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1080 (x : Coord) (h : Valid x) : (2560135 : ℤ) ≤ (-2016 : ℤ) * x 0 + (-1420 : ℤ) * x 1 + (-824 : ℤ) * x 2 + (-228 : ℤ) * x 3 + (153 : ℤ) * x 7 + (-180 : ℤ) * x 21 + (-70 : ℤ) * x 24 + (325 : ℤ) * x 25 + (824 : ℤ) * x 26 + (1420 : ℤ) * x 27 + (2016 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank_154 x h
  have r7 := rank_173 x h
  have r8 := rank_185 x h
  linear_combination 10 * r0 + 10 * r1 + 67 * r2 + 17 * r3 + 71 * r4 + 35 * r5 + 35 * r6 + 18 * r7 + 35 * r8

theorem cut5_1081 (x : Coord) (h : Valid x) : (6948823 : ℤ) ≤ (-5135 : ℤ) * x 0 + (-3571 : ℤ) * x 1 + (-2012 : ℤ) * x 2 + (-712 : ℤ) * x 3 + (-617 : ℤ) * x 7 + (-261 : ℤ) * x 17 + (100 : ℤ) * x 21 + (952 : ℤ) * x 25 + (2276 : ℤ) * x 26 + (3840 : ℤ) * x 27 + (5140 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0118 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_110 x h
  have r5 := rank5_0299 x h
  have r6 := rank5_0458 x h
  have r7 := rank5_0637 x h
  have r8 := rank_142 x h
  have r9 := rank_148 x h
  have r10 := rank_189 x h
  linear_combination 10 * r0 + 10 * r1 + 21 * r2 + 109 * r3 + 58 * r4 + 58 * r5 + 264 * r6 + 5 * r7 + 5 * r8 + 70 * r9 + 172 * r10

theorem cut5_1082 (x : Coord) (h : Valid x) : (6979235 : ℤ) ≤ (-5135 : ℤ) * x 0 + (-3571 : ℤ) * x 1 + (-2012 : ℤ) * x 2 + (-712 : ℤ) * x 3 + (-560 : ℤ) * x 7 + (-370 : ℤ) * x 17 + (-164 : ℤ) * x 21 + (1004 : ℤ) * x 25 + (2276 : ℤ) * x 26 + (3840 : ℤ) * x 27 + (5404 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0118 x h
  have r2 := rank_100 x h
  have r3 := rank_110 x h
  have r4 := rank5_0223 x h
  have r5 := rank5_0299 x h
  have r6 := rank5_0483 x h
  have r7 := rank5_0637 x h
  have r8 := rank_141 x h
  have r9 := rank5_0639 x h
  have r10 := rank_148 x h
  have r11 := rank_189 x h
  have r12 := rank_196 x h
  linear_combination 10 * r0 + 10 * r1 + 78 * r2 + 58 * r3 + 52 * r4 + 58 * r5 + 264 * r6 + 5 * r7 + 5 * r8 + 52 * r9 + 18 * r10 + 120 * r11 + 52 * r12

theorem cut5_1083 (x : Coord) (h : Valid x) : (1439646 : ℤ) ≤ (-1118 : ℤ) * x 0 + (-790 : ℤ) * x 1 + (-462 : ℤ) * x 2 + (-164 : ℤ) * x 3 + (84 : ℤ) * x 7 + (55 : ℤ) * x 20 + (-124 : ℤ) * x 21 + (149 : ℤ) * x 25 + (462 : ℤ) * x 26 + (790 : ℤ) * x 27 + (1118 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank5_0514 x h
  have r6 := rank5_0711 x h
  have r7 := rank_173 x h
  linear_combination 10 * r0 + 10 * r1 + 26 * r2 + 1 * r3 + 58 * r4 + 15 * r5 + 15 * r6 + 29 * r7

theorem cut5_1084 (x : Coord) (h : Valid x) : (1435754 : ℤ) ≤ (-1060 : ℤ) * x 0 + (-732 : ℤ) * x 1 + (-462 : ℤ) * x 2 + (-164 : ℤ) * x 3 + (-58 : ℤ) * x 7 + (55 : ℤ) * x 20 + (-124 : ℤ) * x 21 + (175 : ℤ) * x 25 + (462 : ℤ) * x 26 + (790 : ℤ) * x 27 + (1118 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0138 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank5_0514 x h
  have r6 := rank5_0711 x h
  have r7 := rank_173 x h
  have r8 := rank_189 x h
  linear_combination 10 * r0 + 10 * r1 + 26 * r2 + 1 * r3 + 58 * r4 + 15 * r5 + 15 * r6 + 3 * r7 + 26 * r8

theorem cut5_1085 (x : Coord) (h : Valid x) : (3970567 : ℤ) ≤ (-3068 : ℤ) * x 0 + (-2168 : ℤ) * x 1 + (-1268 : ℤ) * x 2 + (-476 : ℤ) * x 3 + (188 : ℤ) * x 7 + (252 : ℤ) * x 20 + (-358 : ℤ) * x 21 + (435 : ℤ) * x 25 + (1268 : ℤ) * x 26 + (2168 : ℤ) * x 27 + (3027 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0082 x h
  have r2 := rank5_0138 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank5_0514 x h
  have r7 := rank5_0626 x h
  have r8 := rank_173 x h
  have r9 := rank_191 x h
  linear_combination 10 * r0 + 26 * r1 + 62 * r2 + 26 * r3 + 1 * r4 + 162 * r5 + 41 * r6 + 41 * r7 + 55 * r8 + 26 * r9

theorem cut5_1086 (x : Coord) (h : Valid x) : (459866 : ℤ) ≤ (-360 : ℤ) * x 0 + (-252 : ℤ) * x 1 + (-144 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (36 : ℤ) * x 7 + (-51 : ℤ) * x 21 + (27 : ℤ) * x 23 + (45 : ℤ) * x 25 + (144 : ℤ) * x 26 + (252 : ℤ) * x 27 + (360 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0074 x h
  have r2 := rank5_0156 x h
  have r3 := rank_104 x h
  have r4 := rank_136 x h
  have r5 := rank_140 x h
  have r6 := rank5_0519 x h
  have r7 := rank_158 x h
  have r8 := rank5_0711 x h
  have r9 := rank5_0862 x h
  have r10 := rank_173 x h
  have r11 := rank_180 x h
  linear_combination 10 * r0 + 1 * r1 + 3 * r2 + 1 * r3 + 14 * r4 + 8 * r5 + 1 * r6 + 8 * r7 + 1 * r8 + 1 * r9 + 5 * r10 + 1 * r11

theorem cut5_1087 (x : Coord) (h : Valid x) : (2947086 : ℤ) ≤ (-2286 : ℤ) * x 0 + (-1618 : ℤ) * x 1 + (-950 : ℤ) * x 2 + (-334 : ℤ) * x 3 + (137 : ℤ) * x 7 + (115 : ℤ) * x 21 + (-159 : ℤ) * x 22 + (439 : ℤ) * x 25 + (950 : ℤ) * x 26 + (1519 : ℤ) * x 27 + (2187 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_095 x h
  have r2 := rank5_0211 x h
  have r3 := rank5_0214 x h
  have r4 := rank_113 x h
  have r5 := rank5_0269 x h
  have r6 := rank_127 x h
  have r7 := rank_142 x h
  have r8 := rank_158 x h
  have r9 := rank_191 x h
  linear_combination 10 * r0 + 3 * r1 + 3 * r2 + 51 * r3 + 11 * r4 + 51 * r5 + 99 * r6 + 3 * r7 + 52 * r8 + 51 * r9

theorem cut5_1088 (x : Coord) (h : Valid x) : (1466243 : ℤ) ≤ (-1174 : ℤ) * x 0 + (-832 : ℤ) * x 1 + (-491 : ℤ) * x 2 + (-182 : ℤ) * x 3 + (112 : ℤ) * x 7 + (125 : ℤ) * x 14 + (-4 : ℤ) * x 21 + (149 : ℤ) * x 25 + (473 : ℤ) * x 26 + (741 : ℤ) * x 27 + (1083 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0147 x h
  have r2 := rank_097 x h
  have r3 := rank5_0417 x h
  have r4 := rank_151 x h
  have r5 := rank_160 x h
  have r6 := rank5_0732 x h
  have r7 := rank_176 x h
  linear_combination 10 * r0 + 11 * r1 + 25 * r2 + 74 * r3 + 22 * r4 + 1 * r5 + 17 * r6 + 11 * r7

theorem cut5_1089 (x : Coord) (h : Valid x) : (1867590 : ℤ) ≤ (-1458 : ℤ) * x 0 + (-1030 : ℤ) * x 1 + (-602 : ℤ) * x 2 + (-214 : ℤ) * x 3 + (-25 : ℤ) * x 7 + (132 : ℤ) * x 8 + (25 : ℤ) * x 21 + (214 : ℤ) * x 25 + (602 : ℤ) * x 26 + (964 : ℤ) * x 27 + (1392 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0593 x h
  have r4 := rank5_0601 x h
  have r5 := rank_158 x h
  have r6 := rank_186 x h
  linear_combination 10 * r0 + 51 * r1 + 47 * r2 + 33 * r3 + 33 * r4 + 7 * r5 + 33 * r6

theorem cut5_1090 (x : Coord) (h : Valid x) : (3093044 : ℤ) ≤ (-2382 : ℤ) * x 0 + (-1690 : ℤ) * x 1 + (-998 : ℤ) * x 2 + (-306 : ℤ) * x 3 + (206 : ℤ) * x 7 + (-106 : ℤ) * x 10 + (-206 : ℤ) * x 21 + (412 : ℤ) * x 25 + (998 : ℤ) * x 26 + (1690 : ℤ) * x 27 + (2382 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_138 x h
  have r5 := rank5_0689 x h
  have r6 := rank_156 x h
  have r7 := rank_187 x h
  have r8 := rank_198 x h
  linear_combination 10 * r0 + 84 * r1 + 14 * r2 + 92 * r3 + 40 * r4 + 33 * r5 + 7 * r6 + 33 * r7 + 33 * r8

theorem cut5_1091 (x : Coord) (h : Valid x) : (945090 : ℤ) ≤ (-686 : ℤ) * x 0 + (-476 : ℤ) * x 1 + (-295 : ℤ) * x 2 + (-104 : ℤ) * x 3 + (-106 : ℤ) * x 7 + (38 : ℤ) * x 21 + (39 : ℤ) * x 23 + (114 : ℤ) * x 25 + (314 : ℤ) * x 26 + (476 : ℤ) * x 27 + (686 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_115 x h
  have r5 := rank5_0429 x h
  have r6 := rank_123 x h
  have r7 := rank_148 x h
  have r8 := rank5_0793 x h
  have r9 := rank_191 x h
  linear_combination 10 * r0 + 4 * r1 + 7 * r2 + 3 * r3 + 22 * r4 + 7 * r5 + 12 * r6 + 1 * r7 + 29 * r8 + 10 * r9

theorem cut5_1092 (x : Coord) (h : Valid x) : (1173189 : ℤ) ≤ (-915 : ℤ) * x 0 + (-623 : ℤ) * x 1 + (-368 : ℤ) * x 2 + (-97 : ℤ) * x 3 + (70 : ℤ) * x 4 + (-89 : ℤ) * x 7 + (-70 : ℤ) * x 21 + (112 : ℤ) * x 25 + (368 : ℤ) * x 26 + (660 : ℤ) * x 27 + (952 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank5_0200 x h
  have r3 := rank5_0201 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_146 x h
  have r7 := rank_198 x h
  have r8 := rank5_0949 x h
  linear_combination 10 * r0 + 10 * r1 + 3 * r2 + 26 * r3 + 19 * r4 + 37 * r5 + 15 * r6 + 5 * r7 + 21 * r8

theorem cut5_1093 (x : Coord) (h : Valid x) : (6364585 : ℤ) ≤ (-4710 : ℤ) * x 0 + (-3274 : ℤ) * x 1 + (-1838 : ℤ) * x 2 + (-683 : ℤ) * x 3 + (-658 : ℤ) * x 7 + (-92 : ℤ) * x 21 + (352 : ℤ) * x 22 + (693 : ℤ) * x 25 + (2084 : ℤ) * x 26 + (3468 : ℤ) * x 27 + (4658 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0238 x h
  have r5 := rank5_0239 x h
  have r6 := rank5_0458 x h
  have r7 := rank_144 x h
  have r8 := rank5_0685 x h
  have r9 := rank_177 x h
  have r10 := rank_180 x h
  have r11 := rank5_0992 x h
  linear_combination 10 * r0 + 10 * r1 + 14 * r2 + 158 * r3 + 32 * r4 + 20 * r5 + 246 * r6 + 35 * r7 + 35 * r8 + 103 * r9 + 20 * r10 + 35 * r11

theorem cut5_1094 (x : Coord) (h : Valid x) : (6428299 : ℤ) ≤ (-4710 : ℤ) * x 0 + (-3274 : ℤ) * x 1 + (-2084 : ℤ) * x 2 + (-683 : ℤ) * x 3 + (-412 : ℤ) * x 7 + (-338 : ℤ) * x 21 + (352 : ℤ) * x 22 + (693 : ℤ) * x 25 + (2084 : ℤ) * x 26 + (3468 : ℤ) * x 27 + (4904 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0238 x h
  have r5 := rank5_0239 x h
  have r6 := rank_133 x h
  have r7 := rank_144 x h
  have r8 := rank5_0685 x h
  have r9 := rank_177 x h
  have r10 := rank_180 x h
  have r11 := rank5_0992 x h
  linear_combination 10 * r0 + 10 * r1 + 14 * r2 + 158 * r3 + 32 * r4 + 20 * r5 + 246 * r6 + 35 * r7 + 35 * r8 + 103 * r9 + 20 * r10 + 35 * r11

theorem cut5_1095 (x : Coord) (h : Valid x) : (2415266 : ℤ) ≤ (-1814 : ℤ) * x 0 + (-1289 : ℤ) * x 1 + (-756 : ℤ) * x 2 + (-212 : ℤ) * x 3 + (-67 : ℤ) * x 7 + (-186 : ℤ) * x 20 + (37 : ℤ) * x 21 + (267 : ℤ) * x 25 + (776 : ℤ) * x 26 + (1340 : ℤ) * x 27 + (1904 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0327 x h
  have r5 := rank5_0648 x h
  have r6 := rank5_0651 x h
  have r7 := rank5_0666 x h
  have r8 := rank5_0667 x h
  have r9 := rank_185 x h
  linear_combination 10 * r0 + 10 * r1 + 63 * r2 + 39 * r3 + 25 * r4 + 20 * r5 + 25 * r6 + 6 * r7 + 39 * r8 + 45 * r9

theorem cut5_1096 (x : Coord) (h : Valid x) : (2426091 : ℤ) ≤ (-1814 : ℤ) * x 0 + (-1269 : ℤ) * x 1 + (-776 : ℤ) * x 2 + (-212 : ℤ) * x 3 + (-102 : ℤ) * x 7 + (-161 : ℤ) * x 20 + (47 : ℤ) * x 21 + (267 : ℤ) * x 25 + (776 : ℤ) * x 26 + (1340 : ℤ) * x 27 + (1904 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0115 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0649 x h
  have r6 := rank5_0666 x h
  have r7 := rank5_0667 x h
  have r8 := rank_185 x h
  have r9 := rank_189 x h
  linear_combination 10 * r0 + 10 * r1 + 28 * r2 + 35 * r3 + 64 * r4 + 20 * r5 + 51 * r6 + 19 * r7 + 10 * r8 + 35 * r9

theorem cut5_1097 (x : Coord) (h : Valid x) : (1009394 : ℤ) ≤ (-775 : ℤ) * x 0 + (-545 : ℤ) * x 1 + (-315 : ℤ) * x 2 + (-116 : ℤ) * x 3 + (-26 : ℤ) * x 7 + (85 : ℤ) * x 14 + (-56 : ℤ) * x 21 + (116 : ℤ) * x 25 + (315 : ℤ) * x 26 + (545 : ℤ) * x 27 + (772 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0133 x h
  have r2 := rank5_0148 x h
  have r3 := rank_098 x h
  have r4 := rank5_0242 x h
  have r5 := rank5_0256 x h
  have r6 := rank5_0491 x h
  have r7 := rank5_0492 x h
  have r8 := rank5_0513 x h
  have r9 := rank5_0703 x h
  have r10 := rank5_0711 x h
  have r11 := rank5_0846 x h
  have r12 := rank_180 x h
  have r13 := rank5_0922 x h
  linear_combination 10 * r0 + 10 * r1 + 3 * r2 + 10 * r3 + 3 * r4 + 7 * r5 + 10 * r6 + 18 * r7 + 2 * r8 + 8 * r9 + 20 * r10 + 1 * r11 + 10 * r12 + 3 * r13

theorem cut5_1098 (x : Coord) (h : Valid x) : (3552021 : ℤ) ≤ (-2635 : ℤ) * x 0 + (-1831 : ℤ) * x 1 + (-1027 : ℤ) * x 2 + (-367 : ℤ) * x 3 + (63 : ℤ) * x 5 + (-360 : ℤ) * x 7 + (-182 : ℤ) * x 21 + (444 : ℤ) * x 25 + (1161 : ℤ) * x 26 + (1965 : ℤ) * x 27 + (2769 : ℤ) * x 28 := by
  have r0 := rank5_0074 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_115 x h
  have r5 := rank5_0359 x h
  have r6 := rank5_0483 x h
  have r7 := rank_148 x h
  have r8 := rank5_0870 x h
  have r9 := rank5_0915 x h
  have r10 := rank_189 x h
  have r11 := rank_191 x h
  have r12 := rank_198 x h
  linear_combination 10 * r0 + 5 * r1 + 11 * r2 + 82 * r3 + 28 * r4 + 5 * r5 + 134 * r6 + 40 * r7 + 5 * r8 + 28 * r9 + 44 * r10 + 5 * r11 + 5 * r12

theorem cut5_1099 (x : Coord) (h : Valid x) : (2978969 : ℤ) ≤ (-2195 : ℤ) * x 0 + (-1519 : ℤ) * x 1 + (-969 : ℤ) * x 2 + (-343 : ℤ) * x 3 + (47 : ℤ) * x 5 + (-137 : ℤ) * x 7 + (-210 : ℤ) * x 21 + (391 : ℤ) * x 25 + (969 : ℤ) * x 26 + (1645 : ℤ) * x 27 + (2321 : ℤ) * x 28 := by
  have r0 := rank5_0074 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0349 x h
  have r5 := rank5_0359 x h
  have r6 := rank_133 x h
  have r7 := rank_158 x h
  have r8 := rank5_0862 x h
  have r9 := rank_177 x h
  have r10 := rank_189 x h
  have r11 := rank_191 x h
  have r12 := rank_198 x h
  linear_combination 10 * r0 + 5 * r1 + 36 * r2 + 41 * r3 + 12 * r4 + 5 * r5 + 126 * r6 + 40 * r7 + 17 * r8 + 5 * r9 + 31 * r10 + 5 * r11 + 5 * r12


end LeapsInBounds.Proofs.Golomb586Case5Direct
