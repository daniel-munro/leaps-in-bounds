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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank039
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank044
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank116
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank124
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank128
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank130
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1360 (x : Coord) (h : Valid x) : (5037395 : ℤ) ≤ (-3768 : ℤ) * x 0 + (-2632 : ℤ) * x 1 + (-1496 : ℤ) * x 2 + (-502 : ℤ) * x 3 + (-564 : ℤ) * x 7 + (97 : ℤ) * x 14 + (476 : ℤ) * x 21 + (502 : ℤ) * x 25 + (1496 : ℤ) * x 26 + (2632 : ℤ) * x 27 + (3759 : ℤ) * x 28 := by
  have r0 := rank5_0031 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank5_0293 x h
  have r6 := rank_118 x h
  have r7 := rank_150 x h
  have r8 := rank5_0831 x h
  have r9 := rank_180 x h
  have r10 := rank5_1055 x h
  linear_combination 22 * r0 + 7 * r1 + 124 * r2 + 52 * r3 + 22 * r4 + 9 * r5 + 142 * r6 + 66 * r7 + 9 * r8 + 84 * r9 + 31 * r10

theorem cut5_1361 (x : Coord) (h : Valid x) : (4598116 : ℤ) ≤ (-3546 : ℤ) * x 0 + (-2514 : ℤ) * x 1 + (-1482 : ℤ) * x 2 + (-601 : ℤ) * x 3 + (-103 : ℤ) * x 7 + (403 : ℤ) * x 13 + (318 : ℤ) * x 21 + (516 : ℤ) * x 25 + (1383 : ℤ) * x 26 + (2297 : ℤ) * x 27 + (3329 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank5_0178 x h
  have r5 := rank5_0235 x h
  have r6 := rank5_0271 x h
  have r7 := rank5_0390 x h
  have r8 := rank5_0445 x h
  have r9 := rank5_0593 x h
  have r10 := rank5_0714 x h
  have r11 := rank_165 x h
  have r12 := rank_181 x h
  linear_combination 22 * r0 + 13 * r1 + 40 * r2 + 31 * r3 + 14 * r4 + 40 * r5 + 28 * r6 + 99 * r7 + 57 * r8 + 14 * r9 + 66 * r10 + 7 * r11 + 85 * r12

theorem cut5_1362 (x : Coord) (h : Valid x) : (2469132 : ℤ) ≤ (-1905 : ℤ) * x 0 + (-1331 : ℤ) * x 1 + (-825 : ℤ) * x 2 + (-251 : ℤ) * x 3 + (-227 : ℤ) * x 7 + (361 : ℤ) * x 10 + (-63 : ℤ) * x 21 + (251 : ℤ) * x 25 + (773 : ℤ) * x 26 + (1330 : ℤ) * x 27 + (1887 : ℤ) * x 28 := by
  have r0 := rank_090 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0237 x h
  have r3 := rank5_0245 x h
  have r4 := rank_116 x h
  have r5 := rank5_0478 x h
  have r6 := rank_133 x h
  have r7 := rank_150 x h
  have r8 := rank5_0962 x h
  have r9 := rank5_0994 x h
  linear_combination 22 * r0 + 53 * r1 + 17 * r2 + 17 * r3 + 22 * r4 + 52 * r5 + 16 * r6 + 36 * r7 + 50 * r8 + 2 * r9

theorem cut5_1363 (x : Coord) (h : Valid x) : (2468232 : ℤ) ≤ (-1905 : ℤ) * x 0 + (-1331 : ℤ) * x 1 + (-825 : ℤ) * x 2 + (-251 : ℤ) * x 3 + (-225 : ℤ) * x 7 + (361 : ℤ) * x 10 + (-63 : ℤ) * x 21 + (251 : ℤ) * x 25 + (773 : ℤ) * x 26 + (1328 : ℤ) * x 27 + (1887 : ℤ) * x 28 := by
  have r0 := rank_090 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0237 x h
  have r3 := rank5_0245 x h
  have r4 := rank_116 x h
  have r5 := rank5_0478 x h
  have r6 := rank_133 x h
  have r7 := rank_148 x h
  have r8 := rank_150 x h
  have r9 := rank5_0962 x h
  linear_combination 22 * r0 + 53 * r1 + 19 * r2 + 15 * r3 + 22 * r4 + 52 * r5 + 16 * r6 + 2 * r7 + 34 * r8 + 52 * r9

theorem cut5_1364 (x : Coord) (h : Valid x) : (2472440 : ℤ) ≤ (-1921 : ℤ) * x 0 + (-1347 : ℤ) * x 1 + (-825 : ℤ) * x 2 + (-251 : ℤ) * x 3 + (-193 : ℤ) * x 7 + (361 : ℤ) * x 10 + (-63 : ℤ) * x 21 + (251 : ℤ) * x 25 + (773 : ℤ) * x 26 + (1328 : ℤ) * x 27 + (1887 : ℤ) * x 28 := by
  have r0 := rank_090 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0237 x h
  have r3 := rank5_0245 x h
  have r4 := rank_116 x h
  have r5 := rank5_0478 x h
  have r6 := rank_136 x h
  have r7 := rank_148 x h
  have r8 := rank_150 x h
  have r9 := rank5_0962 x h
  linear_combination 22 * r0 + 53 * r1 + 19 * r2 + 15 * r3 + 22 * r4 + 52 * r5 + 16 * r6 + 2 * r7 + 34 * r8 + 52 * r9

theorem cut5_1365 (x : Coord) (h : Valid x) : (9469205 : ℤ) ≤ (-7057 : ℤ) * x 0 + (-4913 : ℤ) * x 1 + (-3062 : ℤ) * x 2 + (-918 : ℤ) * x 3 + (-20 : ℤ) * x 7 + (-564 : ℤ) * x 15 + (-510 : ℤ) * x 21 + (1426 : ℤ) * x 25 + (3062 : ℤ) * x 26 + (5206 : ℤ) * x 27 + (7350 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0260 x h
  have r4 := rank5_0353 x h
  have r5 := rank5_0478 x h
  have r6 := rank5_0503 x h
  have r7 := rank5_0533 x h
  have r8 := rank5_0633 x h
  have r9 := rank5_0634 x h
  have r10 := rank_156 x h
  have r11 := rank5_0730 x h
  have r12 := rank_185 x h
  have r13 := rank_191 x h
  have r14 := rank_198 x h
  linear_combination 22 * r0 + 22 * r1 + 212 * r2 + 30 * r3 + 98 * r4 + 252 * r5 + 18 * r6 + 76 * r7 + 11 * r8 + 19 * r9 + 64 * r10 + 60 * r11 + 30 * r12 + 128 * r13 + 30 * r14

theorem cut5_1366 (x : Coord) (h : Valid x) : (2455384 : ℤ) ≤ (-1973 : ℤ) * x 0 + (-1399 : ℤ) * x 1 + (-825 : ℤ) * x 2 + (-251 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (283 : ℤ) * x 10 + (141 : ℤ) * x 21 + (251 : ℤ) * x 25 + (705 : ℤ) * x 26 + (1279 : ℤ) * x 27 + (1800 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank5_0400 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank5_0962 x h
  linear_combination 22 * r0 + 53 * r1 + 53 * r2 + 3 * r3 + 52 * r4 + 16 * r5 + 36 * r6 + 52 * r7

theorem cut5_1367 (x : Coord) (h : Valid x) : (2457464 : ℤ) ≤ (-1973 : ℤ) * x 0 + (-1399 : ℤ) * x 1 + (-825 : ℤ) * x 2 + (-251 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (283 : ℤ) * x 10 + (125 : ℤ) * x 21 + (251 : ℤ) * x 25 + (721 : ℤ) * x 26 + (1279 : ℤ) * x 27 + (1800 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank5_0400 x h
  have r5 := rank_127 x h
  have r6 := rank_148 x h
  have r7 := rank5_0962 x h
  linear_combination 22 * r0 + 53 * r1 + 53 * r2 + 3 * r3 + 52 * r4 + 16 * r5 + 36 * r6 + 52 * r7

theorem cut5_1368 (x : Coord) (h : Valid x) : (2464172 : ℤ) ≤ (-1973 : ℤ) * x 0 + (-1399 : ℤ) * x 1 + (-825 : ℤ) * x 2 + (-251 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (283 : ℤ) * x 10 + (73 : ℤ) * x 21 + (251 : ℤ) * x 25 + (773 : ℤ) * x 26 + (1279 : ℤ) * x 27 + (1800 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank5_0439 x h
  have r5 := rank_127 x h
  have r6 := rank_148 x h
  have r7 := rank5_0962 x h
  linear_combination 22 * r0 + 53 * r1 + 53 * r2 + 3 * r3 + 52 * r4 + 16 * r5 + 36 * r6 + 52 * r7

theorem cut5_1369 (x : Coord) (h : Valid x) : (2475140 : ℤ) ≤ (-1973 : ℤ) * x 0 + (-1399 : ℤ) * x 1 + (-825 : ℤ) * x 2 + (-251 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (283 : ℤ) * x 10 + (-11 : ℤ) * x 21 + (251 : ℤ) * x 25 + (773 : ℤ) * x 26 + (1347 : ℤ) * x 27 + (1816 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank5_0456 x h
  have r5 := rank_136 x h
  have r6 := rank_148 x h
  have r7 := rank5_0962 x h
  linear_combination 22 * r0 + 53 * r1 + 53 * r2 + 3 * r3 + 52 * r4 + 16 * r5 + 36 * r6 + 52 * r7

theorem cut5_1370 (x : Coord) (h : Valid x) : (2461312 : ℤ) ≤ (-1973 : ℤ) * x 0 + (-1399 : ℤ) * x 1 + (-825 : ℤ) * x 2 + (-251 : ℤ) * x 3 + (41 : ℤ) * x 7 + (231 : ℤ) * x 10 + (73 : ℤ) * x 21 + (251 : ℤ) * x 25 + (773 : ℤ) * x 26 + (1279 : ℤ) * x 27 + (1800 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank5_0953 x h
  linear_combination 22 * r0 + 53 * r1 + 53 * r2 + 3 * r3 + 68 * r4 + 36 * r5 + 52 * r6

theorem cut5_1371 (x : Coord) (h : Valid x) : (2479196 : ℤ) ≤ (-1973 : ℤ) * x 0 + (-1399 : ℤ) * x 1 + (-825 : ℤ) * x 2 + (-251 : ℤ) * x 3 + (41 : ℤ) * x 7 + (231 : ℤ) * x 10 + (-63 : ℤ) * x 21 + (251 : ℤ) * x 25 + (773 : ℤ) * x 26 + (1347 : ℤ) * x 27 + (1868 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_148 x h
  have r6 := rank5_0953 x h
  linear_combination 22 * r0 + 53 * r1 + 53 * r2 + 3 * r3 + 68 * r4 + 36 * r5 + 52 * r6

theorem cut5_1372 (x : Coord) (h : Valid x) : (828145 : ℤ) ≤ (-658 : ℤ) * x 0 + (-450 : ℤ) * x 1 + (-264 : ℤ) * x 2 + (-59 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-27 : ℤ) * x 21 + (-101 : ℤ) * x 23 + (106 : ℤ) * x 25 + (268 : ℤ) * x 26 + (475 : ℤ) * x 27 + (683 : ℤ) * x 28 := by
  have r0 := rank5_0137 x h
  have r1 := rank5_0138 x h
  have r2 := rank5_0252 x h
  have r3 := rank_138 x h
  have r4 := rank5_0528 x h
  have r5 := rank5_0540 x h
  have r6 := rank5_0568 x h
  have r7 := rank5_0627 x h
  have r8 := rank_157 x h
  have r9 := rank5_0837 x h
  have r10 := rank5_0840 x h
  have r11 := rank_198 x h
  have r12 := rank5_1047 x h
  linear_combination 22 * r0 + 15 * r1 + 10 * r2 + 1 * r3 + 2 * r4 + 24 * r5 + 1 * r6 + 3 * r7 + 17 * r8 + 2 * r9 + 3 * r10 + 3 * r11 + 1 * r12

theorem cut5_1373 (x : Coord) (h : Valid x) : (971838 : ℤ) ≤ (-717 : ℤ) * x 0 + (-508 : ℤ) * x 1 + (-327 : ℤ) * x 2 + (-109 : ℤ) * x 3 + (-55 : ℤ) * x 7 + (73 : ℤ) * x 21 + (64 : ℤ) * x 22 + (109 : ℤ) * x 25 + (318 : ℤ) * x 26 + (467 : ℤ) * x 27 + (685 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_106 x h
  have r3 := rank5_0198 x h
  have r4 := rank5_0238 x h
  have r5 := rank_120 x h
  have r6 := rank5_0796 x h
  have r7 := rank_180 x h
  have r8 := rank5_1029 x h
  linear_combination 22 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 31 * r4 + 9 * r5 + 37 * r6 + 4 * r7 + 1 * r8

theorem cut5_1374 (x : Coord) (h : Valid x) : (971948 : ℤ) ≤ (-717 : ℤ) * x 0 + (-508 : ℤ) * x 1 + (-327 : ℤ) * x 2 + (-109 : ℤ) * x 3 + (-55 : ℤ) * x 7 + (73 : ℤ) * x 21 + (63 : ℤ) * x 22 + (109 : ℤ) * x 25 + (318 : ℤ) * x 26 + (468 : ℤ) * x 27 + (685 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_106 x h
  have r3 := rank5_0198 x h
  have r4 := rank5_0238 x h
  have r5 := rank_120 x h
  have r6 := rank5_0796 x h
  have r7 := rank_180 x h
  have r8 := rank5_1042 x h
  linear_combination 22 * r0 + 3 * r1 + 1 * r2 + 1 * r3 + 31 * r4 + 9 * r5 + 37 * r6 + 4 * r7 + 1 * r8

theorem cut5_1375 (x : Coord) (h : Valid x) : (979599 : ℤ) ≤ (-717 : ℤ) * x 0 + (-499 : ℤ) * x 1 + (-323 : ℤ) * x 2 + (-109 : ℤ) * x 3 + (-64 : ℤ) * x 7 + (-35 : ℤ) * x 16 + (104 : ℤ) * x 21 + (109 : ℤ) * x 25 + (318 : ℤ) * x 26 + (499 : ℤ) * x 27 + (717 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank5_0198 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0395 x h
  have r5 := rank_119 x h
  have r6 := rank5_0796 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 22 * r0 + 4 * r1 + 1 * r2 + 31 * r3 + 4 * r4 + 5 * r5 + 37 * r6 + 4 * r7 + 1 * r8

theorem cut5_1376 (x : Coord) (h : Valid x) : (969764 : ℤ) ≤ (-717 : ℤ) * x 0 + (-499 : ℤ) * x 1 + (-318 : ℤ) * x 2 + (-109 : ℤ) * x 3 + (-73 : ℤ) * x 7 + (73 : ℤ) * x 21 + (62 : ℤ) * x 22 + (109 : ℤ) * x 25 + (318 : ℤ) * x 26 + (468 : ℤ) * x 27 + (686 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0198 x h
  have r3 := rank5_0238 x h
  have r4 := rank_118 x h
  have r5 := rank5_0796 x h
  have r6 := rank_180 x h
  have r7 := rank5_1055 x h
  linear_combination 22 * r0 + 4 * r1 + 1 * r2 + 31 * r3 + 9 * r4 + 37 * r5 + 4 * r6 + 1 * r7

theorem cut5_1377 (x : Coord) (h : Valid x) : (970907 : ℤ) ≤ (-717 : ℤ) * x 0 + (-499 : ℤ) * x 1 + (-327 : ℤ) * x 2 + (-109 : ℤ) * x 3 + (-64 : ℤ) * x 7 + (73 : ℤ) * x 21 + (62 : ℤ) * x 22 + (109 : ℤ) * x 25 + (318 : ℤ) * x 26 + (468 : ℤ) * x 27 + (686 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0198 x h
  have r3 := rank5_0238 x h
  have r4 := rank_119 x h
  have r5 := rank5_0796 x h
  have r6 := rank_180 x h
  have r7 := rank5_1055 x h
  linear_combination 22 * r0 + 4 * r1 + 1 * r2 + 31 * r3 + 9 * r4 + 37 * r5 + 4 * r6 + 1 * r7

theorem cut5_1378 (x : Coord) (h : Valid x) : (2364405 : ℤ) ≤ (-1725 : ℤ) * x 0 + (-1209 : ℤ) * x 1 + (-698 : ℤ) * x 2 + (-258 : ℤ) * x 3 + (-88 : ℤ) * x 4 + (-170 : ℤ) * x 7 + (124 : ℤ) * x 21 + (306 : ℤ) * x 25 + (774 : ℤ) * x 26 + (1214 : ℤ) * x 27 + (1730 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_102 x h
  have r3 := rank_113 x h
  have r4 := rank5_0313 x h
  have r5 := rank_123 x h
  have r6 := rank5_0651 x h
  have r7 := rank_144 x h
  have r8 := rank5_0917 x h
  have r9 := rank_194 x h
  have r10 := rank5_1055 x h
  linear_combination 22 * r0 + 30 * r1 + 10 * r2 + 22 * r3 + 10 * r4 + 76 * r5 + 5 * r6 + 25 * r7 + 8 * r8 + 40 * r9 + 10 * r10

theorem cut5_1379 (x : Coord) (h : Valid x) : (7322454 : ℤ) ≤ (-5459 : ℤ) * x 0 + (-3801 : ℤ) * x 1 + (-2248 : ℤ) * x 2 + (-698 : ℤ) * x 3 + (-381 : ℤ) * x 7 + (-396 : ℤ) * x 11 + (561 : ℤ) * x 21 + (852 : ℤ) * x 25 + (2356 : ℤ) * x 26 + (3778 : ℤ) * x 27 + (5436 : ℤ) * x 28 := by
  have r0 := rank5_0003 x h
  have r1 := rank5_0044 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank_124 x h
  have r7 := rank5_0577 x h
  have r8 := rank_148 x h
  have r9 := rank5_0802 x h
  have r10 := rank5_0930 x h
  have r11 := rank5_1055 x h
  linear_combination 23 * r0 + 13 * r1 + 51 * r2 + 144 * r3 + 179 * r4 + 23 * r5 + 92 * r6 + 13 * r7 + 39 * r8 + 108 * r9 + 108 * r10 + 36 * r11


end LeapsInBounds.Proofs.Golomb586Case5Direct
