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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank090
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank101
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank127
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank128
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1160 (x : Coord) (h : Valid x) : (1193177 : ℤ) ≤ (-908 : ℤ) * x 0 + (-636 : ℤ) * x 1 + (-372 : ℤ) * x 2 + (-100 : ℤ) * x 3 + (-3 : ℤ) * x 7 + (-108 : ℤ) * x 13 + (85 : ℤ) * x 21 + (148 : ℤ) * x 25 + (372 : ℤ) * x 26 + (625 : ℤ) * x 27 + (897 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank5_0170 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_124 x h
  have r6 := rank5_0447 x h
  have r7 := rank5_0504 x h
  have r8 := rank5_0725 x h
  have r9 := rank5_0728 x h
  have r10 := rank5_0936 x h
  have r11 := rank5_0978 x h
  linear_combination 12 * r0 + 16 * r1 + 10 * r2 + 2 * r3 + 18 * r4 + 8 * r5 + 11 * r6 + 11 * r7 + 11 * r8 + 11 * r9 + 12 * r10 + 14 * r11

theorem cut5_1161 (x : Coord) (h : Valid x) : (1673390 : ℤ) ≤ (-1280 : ℤ) * x 0 + (-904 : ℤ) * x 1 + (-528 : ℤ) * x 2 + (-200 : ℤ) * x 3 + (14 : ℤ) * x 7 + (76 : ℤ) * x 15 + (-87 : ℤ) * x 21 + (197 : ℤ) * x 25 + (528 : ℤ) * x 26 + (904 : ℤ) * x 27 + (1280 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0132 x h
  have r2 := rank5_0145 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_144 x h
  have r7 := rank5_0705 x h
  have r8 := rank5_0881 x h
  have r9 := rank5_0926 x h
  have r10 := rank5_0957 x h
  have r11 := rank5_0960 x h
  linear_combination 12 * r0 + 12 * r1 + 4 * r2 + 25 * r3 + 15 * r4 + 59 * r5 + 13 * r6 + 12 * r7 + 3 * r8 + 9 * r9 + 13 * r10 + 11 * r11

theorem cut5_1162 (x : Coord) (h : Valid x) : (1360426 : ℤ) ≤ (-1016 : ℤ) * x 0 + (-704 : ℤ) * x 1 + (-432 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-101 : ℤ) * x 7 + (77 : ℤ) * x 15 + (-51 : ℤ) * x 21 + (139 : ℤ) * x 25 + (432 : ℤ) * x 26 + (744 : ℤ) * x 27 + (1051 : ℤ) * x 28 := by
  have r0 := rank5_0062 x h
  have r1 := rank5_0132 x h
  have r2 := rank5_0145 x h
  have r3 := rank5_0146 x h
  have r4 := rank_098 x h
  have r5 := rank_113 x h
  have r6 := rank_133 x h
  have r7 := rank5_0619 x h
  have r8 := rank5_0671 x h
  have r9 := rank5_0880 x h
  have r10 := rank5_0957 x h
  have r11 := rank5_0960 x h
  linear_combination 12 * r0 + 12 * r1 + 4 * r2 + 1 * r3 + 16 * r4 + 18 * r5 + 40 * r6 + 5 * r7 + 17 * r8 + 12 * r9 + 5 * r10 + 14 * r11

theorem cut5_1163 (x : Coord) (h : Valid x) : (1973500 : ℤ) ≤ (-1513 : ℤ) * x 0 + (-1067 : ℤ) * x 1 + (-640 : ℤ) * x 2 + (-241 : ℤ) * x 3 + (-30 : ℤ) * x 7 + (159 : ℤ) * x 10 + (-122 : ℤ) * x 21 + (234 : ℤ) * x 25 + (640 : ℤ) * x 26 + (1067 : ℤ) * x 27 + (1513 : ℤ) * x 28 := by
  have r0 := rank_090 x h
  have r1 := rank_097 x h
  have r2 := rank_099 x h
  have r3 := rank_112 x h
  have r4 := rank5_0350 x h
  have r5 := rank5_0478 x h
  have r6 := rank_136 x h
  have r7 := rank_148 x h
  have r8 := rank5_0703 x h
  have r9 := rank_178 x h
  have r10 := rank5_1018 x h
  linear_combination 12 * r0 + 29 * r1 + 19 * r2 + 9 * r3 + 12 * r4 + 19 * r5 + 56 * r6 + 1 * r7 + 28 * r8 + 19 * r9 + 19 * r10

theorem cut5_1164 (x : Coord) (h : Valid x) : (796471 : ℤ) ≤ (-624 : ℤ) * x 0 + (-442 : ℤ) * x 1 + (-260 : ℤ) * x 2 + (-90 : ℤ) * x 3 + (36 : ℤ) * x 7 + (33 : ℤ) * x 21 + (57 : ℤ) * x 23 + (78 : ℤ) * x 25 + (233 : ℤ) * x 26 + (404 : ℤ) * x 27 + (575 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0125 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank5_0623 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  linear_combination 12 * r0 + 11 * r1 + 8 * r2 + 27 * r3 + 11 * r4 + 2 * r5 + 20 * r6

theorem cut5_1165 (x : Coord) (h : Valid x) : (799981 : ℤ) ≤ (-624 : ℤ) * x 0 + (-442 : ℤ) * x 1 + (-260 : ℤ) * x 2 + (-90 : ℤ) * x 3 + (36 : ℤ) * x 7 + (6 : ℤ) * x 21 + (57 : ℤ) * x 23 + (78 : ℤ) * x 25 + (260 : ℤ) * x 26 + (404 : ℤ) * x 27 + (575 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0125 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0623 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  linear_combination 12 * r0 + 11 * r1 + 8 * r2 + 27 * r3 + 11 * r4 + 2 * r5 + 20 * r6

theorem cut5_1166 (x : Coord) (h : Valid x) : (807082 : ℤ) ≤ (-624 : ℤ) * x 0 + (-442 : ℤ) * x 1 + (-260 : ℤ) * x 2 + (-90 : ℤ) * x 3 + (36 : ℤ) * x 7 + (-48 : ℤ) * x 21 + (57 : ℤ) * x 23 + (78 : ℤ) * x 25 + (260 : ℤ) * x 26 + (431 : ℤ) * x 27 + (602 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0125 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0623 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  linear_combination 12 * r0 + 11 * r1 + 8 * r2 + 27 * r3 + 11 * r4 + 2 * r5 + 20 * r6

theorem cut5_1167 (x : Coord) (h : Valid x) : (2076303 : ℤ) ≤ (-1618 : ℤ) * x 0 + (-1142 : ℤ) * x 1 + (-669 : ℤ) * x 2 + (-232 : ℤ) * x 3 + (-45 : ℤ) * x 7 + (205 : ℤ) * x 14 + (54 : ℤ) * x 21 + (193 : ℤ) * x 25 + (666 : ℤ) * x 26 + (1085 : ℤ) * x 27 + (1503 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0147 x h
  have r2 := rank_098 x h
  have r3 := rank_099 x h
  have r4 := rank5_0242 x h
  have r5 := rank5_0446 x h
  have r6 := rank5_0597 x h
  have r7 := rank_150 x h
  have r8 := rank5_0878 x h
  have r9 := rank5_0895 x h
  have r10 := rank5_0955 x h
  linear_combination 12 * r0 + 21 * r1 + 5 * r2 + 16 * r3 + 58 * r4 + 38 * r5 + 19 * r6 + 27 * r7 + 21 * r8 + 18 * r9 + 3 * r10

theorem cut5_1168 (x : Coord) (h : Valid x) : (1036789 : ℤ) ≤ (-848 : ℤ) * x 0 + (-592 : ℤ) * x 1 + (-336 : ℤ) * x 2 + (-93 : ℤ) * x 3 + (48 : ℤ) * x 4 + (39 : ℤ) * x 7 + (31 : ℤ) * x 21 + (80 : ℤ) * x 25 + (336 : ℤ) * x 26 + (546 : ℤ) * x 27 + (789 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0453 x h
  have r4 := rank_146 x h
  have r5 := rank_165 x h
  have r6 := rank5_0827 x h
  linear_combination 12 * r0 + 29 * r1 + 15 * r2 + 35 * r3 + 13 * r4 + 11 * r5 + 13 * r6

theorem cut5_1169 (x : Coord) (h : Valid x) : (7407142 : ℤ) ≤ (-5573 : ℤ) * x 0 + (-3913 : ℤ) * x 1 + (-2253 : ℤ) * x 2 + (-796 : ℤ) * x 3 + (-689 : ℤ) * x 7 + (563 : ℤ) * x 12 + (-137 : ℤ) * x 21 + (758 : ℤ) * x 25 + (2406 : ℤ) * x 26 + (3987 : ℤ) * x 27 + (5647 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank5_0184 x h
  have r4 := rank_115 x h
  have r5 := rank5_0473 x h
  have r6 := rank5_0580 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  have r9 := rank_180 x h
  have r10 := rank_181 x h
  linear_combination 12 * r0 + 12 * r1 + 1 * r2 + 158 * r3 + 173 * r4 + 153 * r5 + 79 * r6 + 84 * r7 + 5 * r8 + 103 * r9 + 50 * r10

theorem cut5_1170 (x : Coord) (h : Valid x) : (3519119 : ℤ) ≤ (-2696 : ℤ) * x 0 + (-1912 : ℤ) * x 1 + (-1128 : ℤ) * x 2 + (-407 : ℤ) * x 3 + (-140 : ℤ) * x 7 + (207 : ℤ) * x 8 + (139 : ℤ) * x 21 + (407 : ℤ) * x 25 + (1128 : ℤ) * x 26 + (1833 : ℤ) * x 27 + (2569 : ℤ) * x 28 := by
  have r0 := rank_096 x h
  have r1 := rank_097 x h
  have r2 := rank_107 x h
  have r3 := rank5_0197 x h
  have r4 := rank_113 x h
  have r5 := rank_115 x h
  have r6 := rank5_0593 x h
  have r7 := rank5_0623 x h
  have r8 := rank_192 x h
  have r9 := rank5_1055 x h
  linear_combination 12 * r0 + 15 * r1 + 63 * r2 + 1 * r3 + 109 * r4 + 1 * r5 + 79 * r6 + 48 * r7 + 63 * r8 + 1 * r9

theorem cut5_1171 (x : Coord) (h : Valid x) : (8192271 : ℤ) ≤ (-6161 : ℤ) * x 0 + (-4431 : ℤ) * x 1 + (-2685 : ℤ) * x 2 + (-863 : ℤ) * x 3 + (-540 : ℤ) * x 7 + (440 : ℤ) * x 11 + (703 : ℤ) * x 21 + (863 : ℤ) * x 25 + (2517 : ℤ) * x 26 + (4263 : ℤ) * x 27 + (5894 : ℤ) * x 28 := by
  have r0 := rank5_0089 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0269 x h
  have r5 := rank5_0270 x h
  have r6 := rank5_0396 x h
  have r7 := rank_120 x h
  have r8 := rank5_0613 x h
  have r9 := rank_142 x h
  have r10 := rank_146 x h
  have r11 := rank_148 x h
  have r12 := rank_168 x h
  have r13 := rank5_0868 x h
  have r14 := rank5_1028 x h
  linear_combination 12 * r0 + 21 * r1 + 178 * r2 + 103 * r3 + 27 * r4 + 76 * r5 + 76 * r6 + 92 * r7 + 12 * r8 + 76 * r9 + 38 * r10 + 10 * r11 + 76 * r12 + 38 * r13 + 76 * r14

theorem cut5_1172 (x : Coord) (h : Valid x) : (691411 : ℤ) ≤ (-525 : ℤ) * x 0 + (-373 : ℤ) * x 1 + (-221 : ℤ) * x 2 + (-76 : ℤ) * x 3 + (-56 : ℤ) * x 7 + (52 : ℤ) * x 9 + (44 : ℤ) * x 21 + (79 : ℤ) * x 25 + (228 : ℤ) * x 26 + (348 : ℤ) * x 27 + (500 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank_123 x h
  have r6 := rank_163 x h
  have r7 := rank_165 x h
  have r8 := rank5_0804 x h
  have r9 := rank_191 x h
  have r10 := rank5_1053 x h
  linear_combination 12 * r0 + 4 * r1 + 3 * r2 + 20 * r3 + 1 * r4 + 7 * r5 + 1 * r6 + 21 * r7 + 3 * r8 + 3 * r9 + 1 * r10

theorem cut5_1173 (x : Coord) (h : Valid x) : (692307 : ℤ) ≤ (-525 : ℤ) * x 0 + (-373 : ℤ) * x 1 + (-221 : ℤ) * x 2 + (-76 : ℤ) * x 3 + (-56 : ℤ) * x 7 + (52 : ℤ) * x 9 + (37 : ℤ) * x 21 + (79 : ℤ) * x 25 + (228 : ℤ) * x 26 + (355 : ℤ) * x 27 + (500 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank5_0458 x h
  have r6 := rank_163 x h
  have r7 := rank_165 x h
  have r8 := rank5_0804 x h
  have r9 := rank_191 x h
  have r10 := rank5_1053 x h
  linear_combination 12 * r0 + 4 * r1 + 3 * r2 + 20 * r3 + 1 * r4 + 7 * r5 + 1 * r6 + 21 * r7 + 3 * r8 + 3 * r9 + 1 * r10

theorem cut5_1174 (x : Coord) (h : Valid x) : (620154 : ℤ) ≤ (-457 : ℤ) * x 0 + (-319 : ℤ) * x 1 + (-193 : ℤ) * x 2 + (-69 : ℤ) * x 3 + (-44 : ℤ) * x 7 + (-30 : ℤ) * x 16 + (69 : ℤ) * x 21 + (69 : ℤ) * x 25 + (198 : ℤ) * x 26 + (319 : ℤ) * x 27 + (457 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank5_0198 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0395 x h
  have r5 := rank5_0756 x h
  have r6 := rank5_0795 x h
  have r7 := rank5_0796 x h
  have r8 := rank_180 x h
  have r9 := rank5_1055 x h
  linear_combination 12 * r0 + 4 * r1 + 1 * r2 + 21 * r3 + 4 * r4 + 5 * r5 + 5 * r6 + 12 * r7 + 4 * r8 + 1 * r9

theorem cut5_1175 (x : Coord) (h : Valid x) : (1989189 : ℤ) ≤ (-1552 : ℤ) * x 0 + (-1088 : ℤ) * x 1 + (-654 : ℤ) * x 2 + (-196 : ℤ) * x 3 + (158 : ℤ) * x 6 + (-127 : ℤ) * x 7 + (133 : ℤ) * x 21 + (193 : ℤ) * x 25 + (654 : ℤ) * x 26 + (1047 : ℤ) * x 27 + (1432 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_101 x h
  have r2 := rank5_0238 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0343 x h
  have r5 := rank_148 x h
  have r6 := rank5_0677 x h
  have r7 := rank5_0796 x h
  have r8 := rank_167 x h
  have r9 := rank_180 x h
  have r10 := rank5_0981 x h
  have r11 := rank5_1055 x h
  linear_combination 13 * r0 + 12 * r1 + 41 * r2 + 76 * r3 + 3 * r4 + 33 * r5 + 3 * r6 + 30 * r7 + 3 * r8 + 12 * r9 + 3 * r10 + 3 * r11

theorem cut5_1176 (x : Coord) (h : Valid x) : (1521672 : ℤ) ≤ (-1116 : ℤ) * x 0 + (-806 : ℤ) * x 1 + (-493 : ℤ) * x 2 + (-161 : ℤ) * x 3 + (-44 : ℤ) * x 5 + (-59 : ℤ) * x 7 + (165 : ℤ) * x 21 + (161 : ℤ) * x 25 + (465 : ℤ) * x 26 + (778 : ℤ) * x 27 + (1110 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank5_0285 x h
  have r4 := rank_120 x h
  have r5 := rank_148 x h
  have r6 := rank5_0741 x h
  have r7 := rank5_0777 x h
  have r8 := rank5_0831 x h
  have r9 := rank_180 x h
  have r10 := rank5_1055 x h
  linear_combination 13 * r0 + 4 * r1 + 24 * r2 + 37 * r3 + 28 * r4 + 8 * r5 + 6 * r6 + 25 * r7 + 6 * r8 + 12 * r9 + 6 * r10

theorem cut5_1177 (x : Coord) (h : Valid x) : (5238802 : ℤ) ≤ (-4074 : ℤ) * x 0 + (-2886 : ℤ) * x 1 + (-1711 : ℤ) * x 2 + (-523 : ℤ) * x 3 + (378 : ℤ) * x 7 + (-129 : ℤ) * x 16 + (-346 : ℤ) * x 21 + (594 : ℤ) * x 25 + (1711 : ℤ) * x 26 + (2899 : ℤ) * x 27 + (4087 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_092 x h
  have r2 := rank_097 x h
  have r3 := rank5_0285 x h
  have r4 := rank_136 x h
  have r5 := rank_157 x h
  have r6 := rank5_0849 x h
  have r7 := rank5_0859 x h
  linear_combination 13 * r0 + 8 * r1 + 140 * r2 + 19 * r3 + 233 * r4 + 71 * r5 + 13 * r6 + 97 * r7

theorem cut5_1178 (x : Coord) (h : Valid x) : (3322674 : ℤ) ≤ (-2417 : ℤ) * x 0 + (-1771 : ℤ) * x 1 + (-1029 : ℤ) * x 2 + (-371 : ℤ) * x 3 + (-41 : ℤ) * x 7 + (-256 : ℤ) * x 8 + (354 : ℤ) * x 21 + (371 : ℤ) * x 25 + (978 : ℤ) * x 26 + (1720 : ℤ) * x 27 + (2462 : ℤ) * x 28 := by
  have r0 := rank5_0046 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_101 x h
  have r5 := rank5_0194 x h
  have r6 := rank5_0285 x h
  have r7 := rank5_0292 x h
  have r8 := rank_120 x h
  have r9 := rank5_0648 x h
  have r10 := rank_180 x h
  have r11 := rank5_0984 x h
  have r12 := rank5_1055 x h
  linear_combination 13 * r0 + 13 * r1 + 29 * r2 + 13 * r3 + 10 * r4 + 17 * r5 + 17 * r6 + 39 * r7 + 96 * r8 + 45 * r9 + 23 * r10 + 39 * r11 + 17 * r12

theorem cut5_1179 (x : Coord) (h : Valid x) : (1472740 : ℤ) ≤ (-1143 : ℤ) * x 0 + (-811 : ℤ) * x 1 + (-479 : ℤ) * x 2 + (-166 : ℤ) * x 3 + (85 : ℤ) * x 7 + (46 : ℤ) * x 16 + (-116 : ℤ) * x 21 + (166 : ℤ) * x 25 + (479 : ℤ) * x 26 + (811 : ℤ) * x 27 + (1128 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank5_0811 x h
  have r7 := rank5_0838 x h
  have r8 := rank5_0843 x h
  linear_combination 13 * r0 + 17 * r1 + 13 * r2 + 5 * r3 + 66 * r4 + 19 * r5 + 15 * r6 + 5 * r7 + 13 * r8


end LeapsInBounds.Proofs.Golomb586Case5Direct
