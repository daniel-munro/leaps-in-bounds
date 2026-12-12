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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1280 (x : Coord) (h : Valid x) : (1937018 : ℤ) ≤ (-1503 : ℤ) * x 0 + (-1059 : ℤ) * x 1 + (-615 : ℤ) * x 2 + (-217 : ℤ) * x 3 + (78 : ℤ) * x 7 + (-63 : ℤ) * x 13 + (125 : ℤ) * x 21 + (217 : ℤ) * x 25 + (615 : ℤ) * x 26 + (989 : ℤ) * x 27 + (1433 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank5_0937 x h
  have r7 := rank5_0979 x h
  linear_combination 17 * r0 + 30 * r1 + 17 * r2 + 20 * r3 + 70 * r4 + 22 * r5 + 17 * r6 + 29 * r7

theorem cut5_1281 (x : Coord) (h : Valid x) : (1748782 : ℤ) ≤ (-1309 : ℤ) * x 0 + (-905 : ℤ) * x 1 + (-552 : ℤ) * x 2 + (-151 : ℤ) * x 3 + (-29 : ℤ) * x 7 + (-130 : ℤ) * x 13 + (-27 : ℤ) * x 21 + (222 : ℤ) * x 25 + (559 : ℤ) * x 26 + (959 : ℤ) * x 27 + (1363 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank5_0170 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank5_0530 x h
  have r6 := rank5_0636 x h
  have r7 := rank5_0649 x h
  have r8 := rank5_0709 x h
  have r9 := rank5_0936 x h
  have r10 := rank5_0977 x h
  have r11 := rank5_0978 x h
  have r12 := rank5_1013 x h
  linear_combination 17 * r0 + 36 * r1 + 6 * r2 + 18 * r3 + 50 * r4 + 11 * r5 + 3 * r6 + 1 * r7 + 22 * r8 + 9 * r9 + 11 * r10 + 14 * r11 + 4 * r12

theorem cut5_1282 (x : Coord) (h : Valid x) : (1808407 : ℤ) ≤ (-1391 : ℤ) * x 0 + (-979 : ℤ) * x 1 + (-567 : ℤ) * x 2 + (-155 : ℤ) * x 3 + (71 : ℤ) * x 7 + (-153 : ℤ) * x 13 + (4 : ℤ) * x 21 + (233 : ℤ) * x 25 + (567 : ℤ) * x 26 + (979 : ℤ) * x 27 + (1391 : ℤ) * x 28 := by
  have r0 := rank5_0039 x h
  have r1 := rank5_0152 x h
  have r2 := rank5_0153 x h
  have r3 := rank5_0170 x h
  have r4 := rank_100 x h
  have r5 := rank_113 x h
  have r6 := rank_136 x h
  have r7 := rank5_0495 x h
  have r8 := rank5_0529 x h
  have r9 := rank5_0709 x h
  have r10 := rank5_0936 x h
  have r11 := rank5_0978 x h
  linear_combination 17 * r0 + 17 * r1 + 9 * r2 + 15 * r3 + 2 * r4 + 23 * r5 + 28 * r6 + 17 * r7 + 10 * r8 + 27 * r9 + 17 * r10 + 24 * r11

theorem cut5_1283 (x : Coord) (h : Valid x) : (1814754 : ℤ) ≤ (-1402 : ℤ) * x 0 + (-982 : ℤ) * x 1 + (-562 : ℤ) * x 2 + (-197 : ℤ) * x 3 + (26 : ℤ) * x 7 + (-119 : ℤ) * x 19 + (129 : ℤ) * x 21 + (210 : ℤ) * x 25 + (571 : ℤ) * x 26 + (953 : ℤ) * x 27 + (1373 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank5_0453 x h
  have r6 := rank_157 x h
  have r7 := rank5_0850 x h
  have r8 := rank5_0921 x h
  linear_combination 17 * r0 + 6 * r1 + 38 * r2 + 35 * r3 + 8 * r4 + 38 * r5 + 13 * r6 + 17 * r7 + 38 * r8

theorem cut5_1284 (x : Coord) (h : Valid x) : (2134366 : ℤ) ≤ (-1643 : ℤ) * x 0 + (-1159 : ℤ) * x 1 + (-675 : ℤ) * x 2 + (-259 : ℤ) * x 3 + (50 : ℤ) * x 7 + (101 : ℤ) * x 15 + (-134 : ℤ) * x 21 + (242 : ℤ) * x 25 + (675 : ℤ) * x 26 + (1159 : ℤ) * x 27 + (1643 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0132 x h
  have r2 := rank5_0145 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank5_0705 x h
  have r8 := rank5_0872 x h
  have r9 := rank5_0881 x h
  have r10 := rank5_0960 x h
  linear_combination 17 * r0 + 17 * r1 + 9 * r2 + 26 * r3 + 14 * r4 + 82 * r5 + 19 * r6 + 17 * r7 + 9 * r8 + 17 * r9 + 15 * r10

theorem cut5_1285 (x : Coord) (h : Valid x) : (2882692 : ℤ) ≤ (-2175 : ℤ) * x 0 + (-1509 : ℤ) * x 1 + (-931 : ℤ) * x 2 + (-316 : ℤ) * x 3 + (-172 : ℤ) * x 7 + (198 : ℤ) * x 11 + (-134 : ℤ) * x 21 + (265 : ℤ) * x 25 + (931 : ℤ) * x 26 + (1597 : ℤ) * x 27 + (2246 : ℤ) * x 28 := by
  have r0 := rank5_0068 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank5_0512 x h
  have r5 := rank5_0660 x h
  have r6 := rank5_0661 x h
  have r7 := rank_167 x h
  have r8 := rank5_0864 x h
  have r9 := rank5_0869 x h
  have r10 := rank5_0889 x h
  linear_combination 17 * r0 + 79 * r1 + 30 * r2 + 88 * r3 + 17 * r4 + 17 * r5 + 16 * r6 + 17 * r7 + 1 * r8 + 33 * r9 + 18 * r10

theorem cut5_1286 (x : Coord) (h : Valid x) : (1981026 : ℤ) ≤ (-1513 : ℤ) * x 0 + (-1055 : ℤ) * x 1 + (-664 : ℤ) * x 2 + (-206 : ℤ) * x 3 + (-150 : ℤ) * x 7 + (231 : ℤ) * x 10 + (-80 : ℤ) * x 21 + (206 : ℤ) * x 25 + (619 : ℤ) * x 26 + (1077 : ℤ) * x 27 + (1535 : ℤ) * x 28 := by
  have r0 := rank_090 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_116 x h
  have r4 := rank5_0478 x h
  have r5 := rank_133 x h
  have r6 := rank_148 x h
  have r7 := rank5_0962 x h
  linear_combination 17 * r0 + 53 * r1 + 7 * r2 + 17 * r3 + 45 * r4 + 22 * r5 + 23 * r6 + 45 * r7

theorem cut5_1287 (x : Coord) (h : Valid x) : (1986812 : ℤ) ≤ (-1535 : ℤ) * x 0 + (-1077 : ℤ) * x 1 + (-664 : ℤ) * x 2 + (-206 : ℤ) * x 3 + (-106 : ℤ) * x 7 + (231 : ℤ) * x 10 + (-80 : ℤ) * x 21 + (206 : ℤ) * x 25 + (619 : ℤ) * x 26 + (1077 : ℤ) * x 27 + (1535 : ℤ) * x 28 := by
  have r0 := rank_090 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_116 x h
  have r4 := rank5_0478 x h
  have r5 := rank_136 x h
  have r6 := rank_148 x h
  have r7 := rank5_0962 x h
  linear_combination 17 * r0 + 53 * r1 + 7 * r2 + 17 * r3 + 45 * r4 + 22 * r5 + 23 * r6 + 45 * r7

theorem cut5_1288 (x : Coord) (h : Valid x) : (1956644 : ℤ) ≤ (-1511 : ℤ) * x 0 + (-1053 : ℤ) * x 1 + (-595 : ℤ) * x 2 + (-161 : ℤ) * x 3 + (-117 : ℤ) * x 6 + (80 : ℤ) * x 7 + (-80 : ℤ) * x 21 + (206 : ℤ) * x 25 + (619 : ℤ) * x 26 + (1077 : ℤ) * x 27 + (1535 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0158 x h
  have r3 := rank5_0265 x h
  have r4 := rank_136 x h
  have r5 := rank_148 x h
  have r6 := rank5_0951 x h
  linear_combination 17 * r0 + 8 * r1 + 45 * r2 + 24 * r3 + 67 * r4 + 23 * r5 + 45 * r6

theorem cut5_1289 (x : Coord) (h : Valid x) : (1939023 : ℤ) ≤ (-1535 : ℤ) * x 0 + (-1077 : ℤ) * x 1 + (-619 : ℤ) * x 2 + (-206 : ℤ) * x 3 + (80 : ℤ) * x 7 + (54 : ℤ) * x 21 + (117 : ℤ) * x 22 + (161 : ℤ) * x 25 + (595 : ℤ) * x 26 + (986 : ℤ) * x 27 + (1444 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0182 x h
  have r3 := rank5_0232 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank5_0894 x h
  linear_combination 17 * r0 + 8 * r1 + 45 * r2 + 24 * r3 + 67 * r4 + 23 * r5 + 45 * r6

theorem cut5_1290 (x : Coord) (h : Valid x) : (3524886 : ℤ) ≤ (-2718 : ℤ) * x 0 + (-1922 : ℤ) * x 1 + (-1132 : ℤ) * x 2 + (-425 : ℤ) * x 3 + (-63 : ℤ) * x 7 + (365 : ℤ) * x 14 + (-80 : ℤ) * x 21 + (366 : ℤ) * x 25 + (1126 : ℤ) * x 26 + (1900 : ℤ) * x 27 + (2583 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0147 x h
  have r2 := rank5_0148 x h
  have r3 := rank_099 x h
  have r4 := rank5_0242 x h
  have r5 := rank5_0491 x h
  have r6 := rank5_0597 x h
  have r7 := rank5_0624 x h
  have r8 := rank5_0703 x h
  have r9 := rank5_0878 x h
  have r10 := rank5_0955 x h
  linear_combination 17 * r0 + 16 * r1 + 43 * r2 + 16 * r3 + 81 * r4 + 76 * r5 + 22 * r6 + 32 * r7 + 30 * r8 + 59 * r9 + 6 * r10

theorem cut5_1291 (x : Coord) (h : Valid x) : (3345613 : ℤ) ≤ (-2556 : ℤ) * x 0 + (-1758 : ℤ) * x 1 + (-960 : ℤ) * x 2 + (-359 : ℤ) * x 3 + (119 : ℤ) * x 4 + (-342 : ℤ) * x 7 + (88 : ℤ) * x 21 + (376 : ℤ) * x 25 + (1078 : ℤ) * x 26 + (1758 : ℤ) * x 27 + (2556 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0438 x h
  have r6 := rank_123 x h
  have r7 := rank_146 x h
  have r8 := rank5_0949 x h
  have r9 := rank5_0957 x h
  linear_combination 17 * r0 + 17 * r1 + 8 * r2 + 79 * r3 + 41 * r4 + 6 * r5 + 112 * r6 + 40 * r7 + 73 * r8 + 6 * r9

theorem cut5_1292 (x : Coord) (h : Valid x) : (1936334 : ℤ) ≤ (-1535 : ℤ) * x 0 + (-1077 : ℤ) * x 1 + (-619 : ℤ) * x 2 + (-206 : ℤ) * x 3 + (80 : ℤ) * x 7 + (183 : ℤ) * x 21 + (-62 : ℤ) * x 24 + (206 : ℤ) * x 25 + (552 : ℤ) * x 26 + (1010 : ℤ) * x 27 + (1468 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_144 x h
  have r6 := rank_148 x h
  have r7 := rank5_0921 x h
  linear_combination 17 * r0 + 8 * r1 + 45 * r2 + 24 * r3 + 67 * r4 + 17 * r5 + 6 * r6 + 45 * r7

theorem cut5_1293 (x : Coord) (h : Valid x) : (1945044 : ℤ) ≤ (-1535 : ℤ) * x 0 + (-1077 : ℤ) * x 1 + (-619 : ℤ) * x 2 + (-206 : ℤ) * x 3 + (80 : ℤ) * x 7 + (116 : ℤ) * x 21 + (-62 : ℤ) * x 24 + (206 : ℤ) * x 25 + (619 : ℤ) * x 26 + (1010 : ℤ) * x 27 + (1468 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_144 x h
  have r6 := rank_148 x h
  have r7 := rank5_0921 x h
  linear_combination 17 * r0 + 8 * r1 + 45 * r2 + 24 * r3 + 67 * r4 + 17 * r5 + 6 * r6 + 45 * r7

theorem cut5_1294 (x : Coord) (h : Valid x) : (2390835 : ℤ) ≤ (-1813 : ℤ) * x 0 + (-1337 : ℤ) * x 1 + (-775 : ℤ) * x 2 + (-213 : ℤ) * x 3 + (21 : ℤ) * x 7 + (-140 : ℤ) * x 17 + (234 : ℤ) * x 21 + (270 : ℤ) * x 25 + (689 : ℤ) * x 26 + (1251 : ℤ) * x 27 + (1813 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_120 x h
  have r4 := rank5_0639 x h
  have r5 := rank_148 x h
  have r6 := rank_196 x h
  have r7 := rank5_0947 x h
  linear_combination 17 * r0 + 66 * r1 + 27 * r2 + 86 * r3 + 17 * r4 + 11 * r5 + 17 * r6 + 40 * r7

theorem cut5_1295 (x : Coord) (h : Valid x) : (2413109 : ℤ) ≤ (-1899 : ℤ) * x 0 + (-1337 : ℤ) * x 1 + (-775 : ℤ) * x 2 + (-213 : ℤ) * x 3 + (107 : ℤ) * x 7 + (-140 : ℤ) * x 17 + (148 : ℤ) * x 21 + (270 : ℤ) * x 25 + (775 : ℤ) * x 26 + (1251 : ℤ) * x 27 + (1813 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0639 x h
  have r5 := rank_148 x h
  have r6 := rank_196 x h
  have r7 := rank5_0947 x h
  linear_combination 17 * r0 + 66 * r1 + 27 * r2 + 86 * r3 + 17 * r4 + 11 * r5 + 17 * r6 + 40 * r7

theorem cut5_1296 (x : Coord) (h : Valid x) : (4368016 : ℤ) ≤ (-3376 : ℤ) * x 0 + (-2392 : ℤ) * x 1 + (-1408 : ℤ) * x 2 + (-503 : ℤ) * x 3 + (-66 : ℤ) * x 7 + (168 : ℤ) * x 10 + (390 : ℤ) * x 21 + (424 : ℤ) * x 25 + (1300 : ℤ) * x 26 + (2284 : ℤ) * x 27 + (3179 : ℤ) * x 28 := by
  have r0 := rank_096 x h
  have r1 := rank_102 x h
  have r2 := rank_107 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0289 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_174 x h
  have r8 := rank_181 x h
  have r9 := rank5_1055 x h
  linear_combination 17 * r0 + 89 * r1 + 6 * r2 + 89 * r3 + 18 * r4 + 108 * r5 + 68 * r6 + 2 * r7 + 77 * r8 + 18 * r9

theorem cut5_1297 (x : Coord) (h : Valid x) : (1855341 : ℤ) ≤ (-1442 : ℤ) * x 0 + (-1024 : ℤ) * x 1 + (-607 : ℤ) * x 2 + (-189 : ℤ) * x 3 + (121 : ℤ) * x 7 + (-84 : ℤ) * x 12 + (76 : ℤ) * x 21 + (226 : ℤ) * x 25 + (607 : ℤ) * x 26 + (949 : ℤ) * x 27 + (1367 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank_127 x h
  have r5 := rank_157 x h
  have r6 := rank5_0708 x h
  have r7 := rank5_0769 x h
  have r8 := rank5_0838 x h
  have r9 := rank5_0862 x h
  have r10 := rank5_0866 x h
  linear_combination 17 * r0 + 19 * r1 + 17 * r2 + 13 * r3 + 75 * r4 + 1 * r5 + 19 * r6 + 1 * r7 + 13 * r8 + 17 * r9 + 17 * r10

theorem cut5_1298 (x : Coord) (h : Valid x) : (1912249 : ℤ) ≤ (-1499 : ℤ) * x 0 + (-1063 : ℤ) * x 1 + (-627 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (150 : ℤ) * x 7 + (-83 : ℤ) * x 12 + (61 : ℤ) * x 21 + (235 : ℤ) * x 25 + (627 : ℤ) * x 26 + (977 : ℤ) * x 27 + (1413 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank5_0155 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank_127 x h
  have r5 := rank_157 x h
  have r6 := rank5_0838 x h
  have r7 := rank5_0862 x h
  have r8 := rank5_0866 x h
  have r9 := rank5_0951 x h
  linear_combination 17 * r0 + 25 * r1 + 15 * r2 + 7 * r3 + 86 * r4 + 25 * r5 + 7 * r6 + 19 * r7 + 15 * r8 + 2 * r9

theorem cut5_1299 (x : Coord) (h : Valid x) : (967705 : ℤ) ≤ (-720 : ℤ) * x 0 + (-508 : ℤ) * x 1 + (-317 : ℤ) * x 2 + (-108 : ℤ) * x 3 + (-96 : ℤ) * x 7 + (74 : ℤ) * x 12 + (70 : ℤ) * x 21 + (108 : ℤ) * x 25 + (288 : ℤ) * x 26 + (500 : ℤ) * x 27 + (709 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0194 x h
  have r2 := rank_115 x h
  have r3 := rank5_0289 x h
  have r4 := rank_120 x h
  have r5 := rank5_0593 x h
  have r6 := rank5_0754 x h
  have r7 := rank5_0755 x h
  have r8 := rank5_0831 x h
  have r9 := rank5_1055 x h
  linear_combination 17 * r0 + 8 * r1 + 34 * r2 + 1 * r3 + 4 * r4 + 4 * r5 + 7 * r6 + 25 * r7 + 7 * r8 + 1 * r9


end LeapsInBounds.Proofs.Golomb586Case5Direct
