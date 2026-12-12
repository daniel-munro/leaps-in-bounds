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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank039
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank044
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank047
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank124
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0940 (x : Coord) (h : Valid x) : (773021 : ℤ) ≤ (-573 : ℤ) * x 0 + (-397 : ℤ) * x 1 + (-246 : ℤ) * x 2 + (-88 : ℤ) * x 3 + (-52 : ℤ) * x 7 + (41 : ℤ) * x 15 + (-33 : ℤ) * x 21 + (82 : ℤ) * x 25 + (246 : ℤ) * x 26 + (422 : ℤ) * x 27 + (598 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0132 x h
  have r2 := rank5_0145 x h
  have r3 := rank5_0146 x h
  have r4 := rank_098 x h
  have r5 := rank_113 x h
  have r6 := rank_133 x h
  have r7 := rank_144 x h
  have r8 := rank5_0671 x h
  have r9 := rank5_0881 x h
  have r10 := rank5_0957 x h
  have r11 := rank5_0960 x h
  linear_combination 6 * r0 + 6 * r1 + 2 * r2 + 3 * r3 + 8 * r4 + 9 * r5 + 25 * r6 + 5 * r7 + 6 * r8 + 6 * r9 + 5 * r10 + 7 * r11

theorem cut5_0941 (x : Coord) (h : Valid x) : (2251243 : ℤ) ≤ (-1653 : ℤ) * x 0 + (-1145 : ℤ) * x 1 + (-720 : ℤ) * x 2 + (-254 : ℤ) * x 3 + (-164 : ℤ) * x 7 + (91 : ℤ) * x 15 + (-111 : ℤ) * x 21 + (272 : ℤ) * x 25 + (720 : ℤ) * x 26 + (1228 : ℤ) * x 27 + (1736 : ℤ) * x 28 := by
  have r0 := rank5_0062 x h
  have r1 := rank5_0102 x h
  have r2 := rank5_0145 x h
  have r3 := rank5_0146 x h
  have r4 := rank_098 x h
  have r5 := rank_113 x h
  have r6 := rank_133 x h
  have r7 := rank_144 x h
  have r8 := rank5_0925 x h
  have r9 := rank5_0957 x h
  have r10 := rank5_0960 x h
  linear_combination 6 * r0 + 6 * r1 + 22 * r2 + 3 * r3 + 34 * r4 + 21 * r5 + 83 * r6 + 25 * r7 + 12 * r8 + 25 * r9 + 17 * r10

theorem cut5_0942 (x : Coord) (h : Valid x) : (766597 : ℤ) ≤ (-573 : ℤ) * x 0 + (-397 : ℤ) * x 1 + (-221 : ℤ) * x 2 + (-82 : ℤ) * x 3 + (-83 : ℤ) * x 7 + (38 : ℤ) * x 15 + (-8 : ℤ) * x 21 + (85 : ℤ) * x 25 + (246 : ℤ) * x 26 + (422 : ℤ) * x 27 + (573 : ℤ) * x 28 := by
  have r0 := rank5_0062 x h
  have r1 := rank5_0132 x h
  have r2 := rank5_0145 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0458 x h
  have r6 := rank_144 x h
  have r7 := rank5_0671 x h
  have r8 := rank5_0880 x h
  have r9 := rank5_0925 x h
  have r10 := rank5_0957 x h
  have r11 := rank5_0960 x h
  linear_combination 6 * r0 + 6 * r1 + 2 * r2 + 11 * r3 + 9 * r4 + 25 * r5 + 5 * r6 + 6 * r7 + 3 * r8 + 3 * r9 + 5 * r10 + 7 * r11

theorem cut5_0943 (x : Coord) (h : Valid x) : (897474 : ℤ) ≤ (-677 : ℤ) * x 0 + (-473 : ℤ) * x 1 + (-282 : ℤ) * x 2 + (-98 : ℤ) * x 3 + (-91 : ℤ) * x 7 + (86 : ℤ) * x 10 + (-22 : ℤ) * x 21 + (92 : ℤ) * x 25 + (285 : ℤ) * x 26 + (489 : ℤ) * x 27 + (691 : ℤ) * x 28 := by
  have r0 := rank_090 x h
  have r1 := rank_097 x h
  have r2 := rank5_0158 x h
  have r3 := rank_099 x h
  have r4 := rank5_0245 x h
  have r5 := rank_113 x h
  have r6 := rank_115 x h
  have r7 := rank5_0352 x h
  have r8 := rank5_0477 x h
  have r9 := rank_133 x h
  have r10 := rank5_0662 x h
  have r11 := rank_150 x h
  have r12 := rank_178 x h
  have r13 := rank5_0994 x h
  have r14 := rank5_1048 x h
  linear_combination 6 * r0 + 7 * r1 + 1 * r2 + 12 * r3 + 2 * r4 + 8 * r5 + 6 * r6 + 3 * r7 + 11 * r8 + 13 * r9 + 3 * r10 + 10 * r11 + 9 * r12 + 8 * r13 + 3 * r14

theorem cut5_0944 (x : Coord) (h : Valid x) : (2440913 : ℤ) ≤ (-1807 : ℤ) * x 0 + (-1247 : ℤ) * x 1 + (-698 : ℤ) * x 2 + (-238 : ℤ) * x 3 + (-152 : ℤ) * x 7 + (-160 : ℤ) * x 14 + (-102 : ℤ) * x 21 + (330 : ℤ) * x 25 + (798 : ℤ) * x 26 + (1358 : ℤ) * x 27 + (1918 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank5_0150 x h
  have r3 := rank_100 x h
  have r4 := rank5_0262 x h
  have r5 := rank_112 x h
  have r6 := rank5_0480 x h
  have r7 := rank5_0483 x h
  have r8 := rank_161 x h
  have r9 := rank_189 x h
  have r10 := rank5_0945 x h
  have r11 := rank5_0990 x h
  linear_combination 6 * r0 + 6 * r1 + 44 * r2 + 16 * r3 + 11 * r4 + 11 * r5 + 36 * r6 + 64 * r7 + 36 * r8 + 28 * r9 + 16 * r10 + 6 * r11

theorem cut5_0945 (x : Coord) (h : Valid x) : (2746268 : ℤ) ≤ (-2119 : ℤ) * x 0 + (-1487 : ℤ) * x 1 + (-855 : ℤ) * x 2 + (-308 : ℤ) * x 3 + (-59 : ℤ) * x 7 + (229 : ℤ) * x 14 + (-164 : ℤ) * x 21 + (308 : ℤ) * x 25 + (855 : ℤ) * x 26 + (1487 : ℤ) * x 27 + (2113 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_093 x h
  have r2 := rank5_0133 x h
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
  linear_combination 6 * r0 + 25 * r1 + 31 * r2 + 31 * r3 + 6 * r4 + 19 * r5 + 31 * r6 + 39 * r7 + 14 * r8 + 26 * r9 + 53 * r10 + 4 * r11 + 25 * r12 + 6 * r13

theorem cut5_0946 (x : Coord) (h : Valid x) : (1475947 : ℤ) ≤ (-1087 : ℤ) * x 0 + (-749 : ℤ) * x 1 + (-466 : ℤ) * x 2 + (-161 : ℤ) * x 3 + (-91 : ℤ) * x 7 + (-109 : ℤ) * x 21 + (101 : ℤ) * x 23 + (155 : ℤ) * x 25 + (466 : ℤ) * x 26 + (804 : ℤ) * x 27 + (1137 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0074 x h
  have r2 := rank5_0128 x h
  have r3 := rank5_0159 x h
  have r4 := rank_115 x h
  have r5 := rank5_0360 x h
  have r6 := rank_133 x h
  have r7 := rank_148 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0874 x h
  have r10 := rank_198 x h
  have r11 := rank5_0951 x h
  have r12 := rank5_0959 x h
  linear_combination 6 * r0 + 27 * r1 + 5 * r2 + 5 * r3 + 10 * r4 + 5 * r5 + 55 * r6 + 19 * r7 + 10 * r8 + 5 * r9 + 5 * r10 + 12 * r11 + 5 * r12

theorem cut5_0947 (x : Coord) (h : Valid x) : (1471047 : ℤ) ≤ (-1087 : ℤ) * x 0 + (-749 : ℤ) * x 1 + (-411 : ℤ) * x 2 + (-161 : ℤ) * x 3 + (-151 : ℤ) * x 7 + (-109 : ℤ) * x 21 + (101 : ℤ) * x 23 + (155 : ℤ) * x 25 + (466 : ℤ) * x 26 + (804 : ℤ) * x 27 + (1142 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0074 x h
  have r2 := rank5_0159 x h
  have r3 := rank_115 x h
  have r4 := rank5_0318 x h
  have r5 := rank5_0360 x h
  have r6 := rank5_0483 x h
  have r7 := rank_148 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0870 x h
  have r10 := rank5_0874 x h
  have r11 := rank_198 x h
  have r12 := rank5_0951 x h
  have r13 := rank5_0959 x h
  linear_combination 6 * r0 + 27 * r1 + 10 * r2 + 5 * r3 + 5 * r4 + 5 * r5 + 55 * r6 + 19 * r7 + 5 * r8 + 5 * r9 + 5 * r10 + 5 * r11 + 12 * r12 + 5 * r13

theorem cut5_0948 (x : Coord) (h : Valid x) : (2648499 : ℤ) ≤ (-2061 : ℤ) * x 0 + (-1463 : ℤ) * x 1 + (-865 : ℤ) * x 2 + (-331 : ℤ) * x 3 + (56 : ℤ) * x 7 + (150 : ℤ) * x 11 + (67 : ℤ) * x 21 + (267 : ℤ) * x 25 + (865 : ℤ) * x 26 + (1367 : ℤ) * x 27 + (1948 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0076 x h
  have r2 := rank_098 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0269 x h
  have r5 := rank_127 x h
  have r6 := rank5_0621 x h
  have r7 := rank5_0660 x h
  have r8 := rank_174 x h
  have r9 := rank5_0869 x h
  linear_combination 6 * r0 + 2 * r1 + 69 * r2 + 15 * r3 + 15 * r4 + 96 * r5 + 2 * r6 + 30 * r7 + 32 * r8 + 32 * r9

theorem cut5_0949 (x : Coord) (h : Valid x) : (1109509 : ℤ) ≤ (-865 : ℤ) * x 0 + (-611 : ℤ) * x 1 + (-364 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (7 : ℤ) * x 7 + (109 : ℤ) * x 14 + (21 : ℤ) * x 21 + (110 : ℤ) * x 25 + (357 : ℤ) * x 26 + (570 : ℤ) * x 27 + (805 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0147 x h
  have r2 := rank_098 x h
  have r3 := rank_099 x h
  have r4 := rank5_0234 x h
  have r5 := rank5_0242 x h
  have r6 := rank5_0417 x h
  have r7 := rank5_0446 x h
  have r8 := rank5_0597 x h
  have r9 := rank5_0602 x h
  have r10 := rank_151 x h
  have r11 := rank5_0878 x h
  have r12 := rank5_0879 x h
  have r13 := rank5_0955 x h
  linear_combination 6 * r0 + 13 * r1 + 11 * r2 + 1 * r3 + 1 * r4 + 19 * r5 + 16 * r6 + 16 * r7 + 7 * r8 + 1 * r9 + 16 * r10 + 12 * r11 + 1 * r12 + 7 * r13

theorem cut5_0950 (x : Coord) (h : Valid x) : (1299588 : ℤ) ≤ (-998 : ℤ) * x 0 + (-706 : ℤ) * x 1 + (-414 : ℤ) * x 2 + (-122 : ℤ) * x 3 + (83 : ℤ) * x 7 + (-105 : ℤ) * x 14 + (-66 : ℤ) * x 21 + (210 : ℤ) * x 25 + (414 : ℤ) * x 26 + (706 : ℤ) * x 27 + (998 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0150 x h
  have r2 := rank_097 x h
  have r3 := rank_112 x h
  have r4 := rank5_0482 x h
  have r5 := rank5_0531 x h
  have r6 := rank5_0532 x h
  have r7 := rank_161 x h
  have r8 := rank_189 x h
  have r9 := rank_198 x h
  linear_combination 6 * r0 + 27 * r1 + 8 * r2 + 7 * r3 + 10 * r4 + 37 * r5 + 7 * r6 + 17 * r7 + 20 * r8 + 7 * r9

theorem cut5_0951 (x : Coord) (h : Valid x) : (894825 : ℤ) ≤ (-671 : ℤ) * x 0 + (-459 : ℤ) * x 1 + (-294 : ℤ) * x 2 + (-82 : ℤ) * x 3 + (-34 : ℤ) * x 7 + (34 : ℤ) * x 21 + (-100 : ℤ) * x 22 + (96 : ℤ) * x 25 + (294 : ℤ) * x 26 + (502 : ℤ) * x 27 + (714 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank5_0269 x h
  have r4 := rank_124 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 6 * r0 + 43 * r1 + 1 * r2 + 14 * r3 + 4 * r4 + 24 * r5 + 14 * r6

theorem cut5_0952 (x : Coord) (h : Valid x) : (895861 : ℤ) ≤ (-671 : ℤ) * x 0 + (-459 : ℤ) * x 1 + (-294 : ℤ) * x 2 + (-82 : ℤ) * x 3 + (-34 : ℤ) * x 7 + (26 : ℤ) * x 21 + (-100 : ℤ) * x 22 + (96 : ℤ) * x 25 + (294 : ℤ) * x 26 + (506 : ℤ) * x 27 + (718 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank5_0269 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 6 * r0 + 43 * r1 + 1 * r2 + 14 * r3 + 4 * r4 + 24 * r5 + 14 * r6

theorem cut5_0953 (x : Coord) (h : Valid x) : (1468266 : ℤ) ≤ (-1113 : ℤ) * x 0 + (-781 : ℤ) * x 1 + (-449 : ℤ) * x 2 + (-148 : ℤ) * x 3 + (-147 : ℤ) * x 7 + (111 : ℤ) * x 12 + (41 : ℤ) * x 21 + (148 : ℤ) * x 25 + (474 : ℤ) * x 26 + (770 : ℤ) * x 27 + (1094 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_097 x h
  have r2 := rank5_0184 x h
  have r3 := rank5_0188 x h
  have r4 := rank_115 x h
  have r5 := rank5_0429 x h
  have r6 := rank5_0580 x h
  have r7 := rank5_0623 x h
  have r8 := rank_148 x h
  have r9 := rank5_0741 x h
  have r10 := rank_169 x h
  have r11 := rank5_0831 x h
  have r12 := rank_180 x h
  linear_combination 6 * r0 + 1 * r1 + 24 * r2 + 6 * r3 + 39 * r4 + 25 * r5 + 11 * r6 + 2 * r7 + 16 * r8 + 6 * r9 + 5 * r10 + 1 * r11 + 24 * r12

theorem cut5_0954 (x : Coord) (h : Valid x) : (1411073 : ℤ) ≤ (-1065 : ℤ) * x 0 + (-737 : ℤ) * x 1 + (-440 : ℤ) * x 2 + (-122 : ℤ) * x 3 + (-66 : ℤ) * x 7 + (-92 : ℤ) * x 20 + (32 : ℤ) * x 21 + (156 : ℤ) * x 25 + (450 : ℤ) * x 26 + (778 : ℤ) * x 27 + (1106 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0115 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_106 x h
  have r5 := rank5_0224 x h
  have r6 := rank_113 x h
  have r7 := rank5_0648 x h
  have r8 := rank5_0666 x h
  have r9 := rank_148 x h
  have r10 := rank_189 x h
  have r11 := rank_191 x h
  linear_combination 6 * r0 + 6 * r1 + 10 * r2 + 22 * r3 + 2 * r4 + 2 * r5 + 38 * r6 + 10 * r7 + 31 * r8 + 11 * r9 + 22 * r10 + 4 * r11

theorem cut5_0955 (x : Coord) (h : Valid x) : (10219951 : ℤ) ≤ (-7553 : ℤ) * x 0 + (-5253 : ℤ) * x 1 + (-3294 : ℤ) * x 2 + (-1126 : ℤ) * x 3 + (373 : ℤ) * x 5 + (-1102 : ℤ) * x 7 + (597 : ℤ) * x 21 + (1139 : ℤ) * x 25 + (3413 : ℤ) * x 26 + (5253 : ℤ) * x 27 + (7553 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0380 x h
  have r5 := rank5_0429 x h
  have r6 := rank_123 x h
  have r7 := rank_148 x h
  have r8 := rank5_0793 x h
  have r9 := rank_177 x h
  have r10 := rank_180 x h
  have r11 := rank5_0960 x h
  have r12 := rank5_1054 x h
  linear_combination 6 * r0 + 234 * r1 + 52 * r2 + 296 * r3 + 13 * r4 + 45 * r5 + 74 * r6 + 11 * r7 + 341 * r8 + 7 * r9 + 45 * r10 + 13 * r11 + 13 * r12

theorem cut5_0956 (x : Coord) (h : Valid x) : (1993710 : ℤ) ≤ (-1544 : ℤ) * x 0 + (-1096 : ℤ) * x 1 + (-648 : ℤ) * x 2 + (-257 : ℤ) * x 3 + (-30 : ℤ) * x 7 + (220 : ℤ) * x 13 + (40 : ℤ) * x 21 + (200 : ℤ) * x 25 + (648 : ℤ) * x 26 + (1023 : ℤ) * x 27 + (1444 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank5_0163 x h
  have r4 := rank5_0244 x h
  have r5 := rank5_0259 x h
  have r6 := rank5_0425 x h
  have r7 := rank5_0575 x h
  have r8 := rank5_0668 x h
  have r9 := rank5_0669 x h
  have r10 := rank_169 x h
  have r11 := rank_178 x h
  have r12 := rank_181 x h
  linear_combination 6 * r0 + 7 * r1 + 39 * r2 + 2 * r3 + 26 * r4 + 6 * r5 + 57 * r6 + 16 * r7 + 7 * r8 + 17 * r9 + 1 * r10 + 8 * r11 + 32 * r12

theorem cut5_0957 (x : Coord) (h : Valid x) : (1005327 : ℤ) ≤ (-804 : ℤ) * x 0 + (-566 : ℤ) * x 1 + (-333 : ℤ) * x 2 + (-95 : ℤ) * x 3 + (113 : ℤ) * x 6 + (-44 : ℤ) * x 7 + (28 : ℤ) * x 21 + (98 : ℤ) * x 25 + (333 : ℤ) * x 26 + (523 : ℤ) * x 27 + (747 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0299 x h
  have r4 := rank_133 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_173 x h
  have r8 := rank_187 x h
  linear_combination 6 * r0 + 48 * r1 + 14 * r2 + 3 * r3 + 5 * r4 + 3 * r5 + 24 * r6 + 13 * r7 + 3 * r8

theorem cut5_0958 (x : Coord) (h : Valid x) : (4535210 : ℤ) ≤ (-3518 : ℤ) * x 0 + (-2506 : ℤ) * x 1 + (-1494 : ℤ) * x 2 + (-518 : ℤ) * x 3 + (-81 : ℤ) * x 7 + (500 : ℤ) * x 12 + (-77 : ℤ) * x 21 + (482 : ℤ) * x 25 + (1494 : ℤ) * x 26 + (2455 : ℤ) * x 27 + (3263 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0160 x h
  have r2 := rank5_0162 x h
  have r3 := rank5_0184 x h
  have r4 := rank5_0248 x h
  have r5 := rank5_0485 x h
  have r6 := rank5_0580 x h
  have r7 := rank5_0606 x h
  have r8 := rank5_0659 x h
  have r9 := rank5_0789 x h
  have r10 := rank5_0822 x h
  have r11 := rank5_0857 x h
  linear_combination 6 * r0 + 57 * r1 + 24 * r2 + 12 * r3 + 116 * r4 + 92 * r5 + 15 * r6 + 63 * r7 + 24 * r8 + 36 * r9 + 25 * r10 + 36 * r11

theorem cut5_0959 (x : Coord) (h : Valid x) : (890591 : ℤ) ≤ (-671 : ℤ) * x 0 + (-459 : ℤ) * x 1 + (-294 : ℤ) * x 2 + (-82 : ℤ) * x 3 + (-26 : ℤ) * x 7 + (40 : ℤ) * x 21 + (-100 : ℤ) * x 22 + (82 : ℤ) * x 25 + (294 : ℤ) * x 26 + (502 : ℤ) * x 27 + (714 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank5_0269 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_177 x h
  linear_combination 6 * r0 + 47 * r1 + 5 * r2 + 6 * r3 + 4 * r4 + 24 * r5 + 8 * r6 + 6 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
