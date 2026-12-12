/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank039
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank121
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank127
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank129
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1420 (x : Coord) (h : Valid x) : (5622277 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-3095 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (-127 : ℤ) * x 18 + (577 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0289 x h
  have r6 := rank_120 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  have r9 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 102 * r2 + 34 * r3 + 55 * r4 + 34 * r5 + 163 * r6 + 75 * r7 + 102 * r8 + 34 * r9

theorem cut5_1421 (x : Coord) (h : Valid x) : (5853858 : ℤ) ≤ (-4478 : ℤ) * x 0 + (-3170 : ℤ) * x 1 + (-1887 : ℤ) * x 2 + (-579 : ℤ) * x 3 + (-78 : ℤ) * x 7 + (-178 : ℤ) * x 15 + (740 : ℤ) * x 21 + (579 : ℤ) * x 25 + (1709 : ℤ) * x 26 + (3017 : ℤ) * x 27 + (4325 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank5_0399 x h
  have r6 := rank5_0408 x h
  have r7 := rank_148 x h
  have r8 := rank_180 x h
  have r9 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 141 * r2 + 55 * r3 + 29 * r4 + 25 * r5 + 153 * r6 + 75 * r7 + 112 * r8 + 29 * r9

theorem cut5_1422 (x : Coord) (h : Valid x) : (17148017 : ℤ) ≤ (-13072 : ℤ) * x 0 + (-9254 : ℤ) * x 1 + (-5436 : ℤ) * x 2 + (-2048 : ℤ) * x 3 + (48 : ℤ) * x 7 + (1545 : ℤ) * x 20 + (-940 : ℤ) * x 21 + (2004 : ℤ) * x 25 + (5233 : ℤ) * x 26 + (9051 : ℤ) * x 27 + (12869 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0081 x h
  have r2 := rank5_0082 x h
  have r3 := rank5_0138 x h
  have r4 := rank5_0139 x h
  have r5 := rank_104 x h
  have r6 := rank5_0206 x h
  have r7 := rank5_0280 x h
  have r8 := rank5_0360 x h
  have r9 := rank_136 x h
  have r10 := rank5_0517 x h
  have r11 := rank5_0563 x h
  have r12 := rank_180 x h
  have r13 := rank_192 x h
  have r14 := rank5_0973 x h
  have r15 := rank5_1049 x h
  linear_combination 25 * r0 + 35 * r1 + 69 * r2 + 252 * r3 + 25 * r4 + 27 * r5 + 52 * r6 + 160 * r7 + 52 * r8 + 587 * r9 + 27 * r10 + 203 * r11 + 34 * r12 + 122 * r13 + 212 * r14 + 27 * r15

theorem cut5_1423 (x : Coord) (h : Valid x) : (4825545 : ℤ) ≤ (-3715 : ℤ) * x 0 + (-2625 : ℤ) * x 1 + (-1563 : ℤ) * x 2 + (-598 : ℤ) * x 3 + (121 : ℤ) * x 7 + (303 : ℤ) * x 15 + (-243 : ℤ) * x 21 + (501 : ℤ) * x 25 + (1535 : ℤ) * x 26 + (2597 : ℤ) * x 27 + (3687 : ℤ) * x 28 := by
  have r0 := rank5_0061 x h
  have r1 := rank5_0145 x h
  have r2 := rank5_0146 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank5_0587 x h
  have r7 := rank5_0705 x h
  have r8 := rank5_0881 x h
  have r9 := rank5_0898 x h
  have r10 := rank5_0899 x h
  linear_combination 25 * r0 + 105 * r1 + 20 * r2 + 5 * r3 + 43 * r4 + 166 * r5 + 28 * r6 + 56 * r7 + 53 * r8 + 16 * r9 + 28 * r10

theorem cut5_1424 (x : Coord) (h : Valid x) : (4830885 : ℤ) ≤ (-3715 : ℤ) * x 0 + (-2625 : ℤ) * x 1 + (-1563 : ℤ) * x 2 + (-598 : ℤ) * x 3 + (121 : ℤ) * x 7 + (283 : ℤ) * x 15 + (-243 : ℤ) * x 21 + (521 : ℤ) * x 25 + (1535 : ℤ) * x 26 + (2597 : ℤ) * x 27 + (3687 : ℤ) * x 28 := by
  have r0 := rank5_0061 x h
  have r1 := rank5_0145 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank5_0587 x h
  have r6 := rank5_0705 x h
  have r7 := rank5_0881 x h
  have r8 := rank5_0898 x h
  have r9 := rank5_0899 x h
  have r10 := rank5_0961 x h
  linear_combination 25 * r0 + 105 * r1 + 25 * r2 + 43 * r3 + 166 * r4 + 28 * r5 + 56 * r6 + 53 * r7 + 16 * r8 + 8 * r9 + 20 * r10

theorem cut5_1425 (x : Coord) (h : Valid x) : (4778327 : ℤ) ≤ (-3715 : ℤ) * x 0 + (-2625 : ℤ) * x 1 + (-1563 : ℤ) * x 2 + (-598 : ℤ) * x 3 + (141 : ℤ) * x 7 + (283 : ℤ) * x 15 + (89 : ℤ) * x 21 + (501 : ℤ) * x 25 + (1535 : ℤ) * x 26 + (2431 : ℤ) * x 27 + (3521 : ℤ) * x 28 := by
  have r0 := rank5_0061 x h
  have r1 := rank5_0145 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank5_0587 x h
  have r6 := rank5_0705 x h
  have r7 := rank_176 x h
  have r8 := rank5_0881 x h
  have r9 := rank5_0898 x h
  have r10 := rank5_0899 x h
  linear_combination 25 * r0 + 115 * r1 + 15 * r2 + 43 * r3 + 166 * r4 + 28 * r5 + 56 * r6 + 10 * r7 + 43 * r8 + 16 * r9 + 28 * r10

theorem cut5_1426 (x : Coord) (h : Valid x) : (3271187 : ℤ) ≤ (-2532 : ℤ) * x 0 + (-1778 : ℤ) * x 1 + (-1024 : ℤ) * x 2 + (-277 : ℤ) * x 3 + (145 : ℤ) * x 7 + (-233 : ℤ) * x 13 + (-72 : ℤ) * x 21 + (409 : ℤ) * x 25 + (1038 : ℤ) * x 26 + (1785 : ℤ) * x 27 + (2539 : ℤ) * x 28 := by
  have r0 := rank5_0067 x h
  have r1 := rank5_0153 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank5_0530 x h
  have r7 := rank5_0636 x h
  have r8 := rank5_0709 x h
  have r9 := rank5_0936 x h
  have r10 := rank5_0977 x h
  have r11 := rank5_0978 x h
  have r12 := rank5_1013 x h
  linear_combination 25 * r0 + 76 * r1 + 8 * r2 + 4 * r3 + 36 * r4 + 89 * r5 + 21 * r6 + 7 * r7 + 42 * r8 + 11 * r9 + 21 * r10 + 30 * r11 + 7 * r12

theorem cut5_1427 (x : Coord) (h : Valid x) : (5624072 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-2932 : ℤ) * x 1 + (-1664 : ℤ) * x 2 + (-661 : ℤ) * x 3 + (-636 : ℤ) * x 7 + (347 : ℤ) * x 10 + (90 : ℤ) * x 21 + (593 : ℤ) * x 25 + (1827 : ℤ) * x 26 + (3036 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank_090 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank5_0438 x h
  have r6 := rank5_0458 x h
  have r7 := rank5_0645 x h
  have r8 := rank_148 x h
  have r9 := rank_178 x h
  have r10 := rank5_0948 x h
  have r11 := rank5_1048 x h
  have r12 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 30 * r3 + 59 * r4 + 59 * r5 + 104 * r6 + 34 * r7 + 41 * r8 + 68 * r9 + 34 * r10 + 25 * r11 + 9 * r12

theorem cut5_1428 (x : Coord) (h : Valid x) : (7657366 : ℤ) ≤ (-5927 : ℤ) * x 0 + (-4205 : ℤ) * x 1 + (-2483 : ℤ) * x 2 + (-1002 : ℤ) * x 3 + (-72 : ℤ) * x 7 + (764 : ℤ) * x 13 + (213 : ℤ) * x 21 + (761 : ℤ) * x 25 + (2483 : ℤ) * x 26 + (3884 : ℤ) * x 27 + (5584 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank5_0178 x h
  have r4 := rank5_0235 x h
  have r5 := rank5_0244 x h
  have r6 := rank5_0271 x h
  have r7 := rank5_0425 x h
  have r8 := rank5_0445 x h
  have r9 := rank5_0574 x h
  have r10 := rank5_0668 x h
  have r11 := rank5_0669 x h
  have r12 := rank_181 x h
  linear_combination 25 * r0 + 53 * r1 + 81 * r2 + 40 * r3 + 59 * r4 + 22 * r5 + 58 * r6 + 201 * r7 + 21 * r8 + 40 * r9 + 20 * r10 + 80 * r11 + 161 * r12

theorem cut5_1429 (x : Coord) (h : Valid x) : (13447707 : ℤ) ≤ (-10050 : ℤ) * x 0 + (-7012 : ℤ) * x 1 + (-3974 : ℤ) * x 2 + (-1344 : ℤ) * x 3 + (-1332 : ℤ) * x 7 + (326 : ℤ) * x 17 + (523 : ℤ) * x 21 + (1419 : ℤ) * x 25 + (4382 : ℤ) * x 26 + (7012 : ℤ) * x 27 + (10050 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0289 x h
  have r6 := rank_123 x h
  have r7 := rank_148 x h
  have r8 := rank_180 x h
  have r9 := rank_191 x h
  have r10 := rank5_1055 x h
  linear_combination 25 * r0 + 25 * r1 + 35 * r2 + 326 * r3 + 130 * r4 + 69 * r5 + 408 * r6 + 175 * r7 + 207 * r8 + 50 * r9 + 69 * r10

theorem cut5_1430 (x : Coord) (h : Valid x) : (13397831 : ℤ) ≤ (-9925 : ℤ) * x 0 + (-6927 : ℤ) * x 1 + (-3929 : ℤ) * x 2 + (-1324 : ℤ) * x 3 + (-1297 : ℤ) * x 7 + (-593 : ℤ) * x 18 + (904 : ℤ) * x 21 + (1917 : ℤ) * x 25 + (4322 : ℤ) * x 26 + (6927 : ℤ) * x 27 + (9925 : ℤ) * x 28 := by
  have r0 := rank5_0083 x h
  have r1 := rank5_0115 x h
  have r2 := rank_097 x h
  have r3 := rank5_0223 x h
  have r4 := rank_113 x h
  have r5 := rank5_0289 x h
  have r6 := rank_123 x h
  have r7 := rank_148 x h
  have r8 := rank_191 x h
  have r9 := rank5_1055 x h
  linear_combination 25 * r0 + 25 * r1 + 35 * r2 + 321 * r3 + 130 * r4 + 74 * r5 + 393 * r6 + 175 * r7 + 247 * r8 + 74 * r9

theorem cut5_1431 (x : Coord) (h : Valid x) : (2626221 : ℤ) ≤ (-2104 : ℤ) * x 0 + (-1466 : ℤ) * x 1 + (-828 : ℤ) * x 2 + (-216 : ℤ) * x 3 + (40 : ℤ) * x 7 + (283 : ℤ) * x 20 + (-82 : ℤ) * x 21 + (242 : ℤ) * x 25 + (779 : ℤ) * x 26 + (1390 : ℤ) * x 27 + (1962 : ℤ) * x 28 := by
  have r0 := rank5_0005 x h
  have r1 := rank5_0055 x h
  have r2 := rank5_0079 x h
  have r3 := rank5_0138 x h
  have r4 := rank5_0246 x h
  have r5 := rank_113 x h
  have r6 := rank5_0278 x h
  have r7 := rank_136 x h
  have r8 := rank5_0521 x h
  have r9 := rank5_0563 x h
  have r10 := rank_168 x h
  have r11 := rank5_1021 x h
  have r12 := rank5_1032 x h
  have r13 := rank5_1036 x h
  linear_combination 26 * r0 + 16 * r1 + 1 * r2 + 52 * r3 + 16 * r4 + 14 * r5 + 16 * r6 + 53 * r7 + 25 * r8 + 49 * r9 + 26 * r10 + 1 * r11 + 15 * r12 + 9 * r13

theorem cut5_1432 (x : Coord) (h : Valid x) : (11067586 : ℤ) ≤ (-8231 : ℤ) * x 0 + (-5729 : ℤ) * x 1 + (-3227 : ℤ) * x 2 + (-1110 : ℤ) * x 3 + (-1189 : ℤ) * x 7 + (299 : ℤ) * x 14 + (-47 : ℤ) * x 21 + (1277 : ℤ) * x 25 + (3612 : ℤ) * x 26 + (6114 : ℤ) * x 27 + (8231 : ℤ) * x 28 := by
  have r0 := rank5_0031 x h
  have r1 := rank5_0063 x h
  have r2 := rank5_0109 x h
  have r3 := rank5_0147 x h
  have r4 := rank5_0148 x h
  have r5 := rank_098 x h
  have r6 := rank_113 x h
  have r7 := rank_115 x h
  have r8 := rank5_0458 x h
  have r9 := rank_150 x h
  have r10 := rank_159 x h
  have r11 := rank_177 x h
  have r12 := rank_191 x h
  have r13 := rank5_1053 x h
  linear_combination 26 * r0 + 9 * r1 + 9 * r2 + 30 * r3 + 93 * r4 + 170 * r5 + 90 * r6 + 35 * r7 + 385 * r8 + 106 * r9 + 35 * r10 + 105 * r11 + 123 * r12 + 35 * r13

theorem cut5_1433 (x : Coord) (h : Valid x) : (4554125 : ℤ) ≤ (-3389 : ℤ) * x 0 + (-2349 : ℤ) * x 1 + (-1309 : ℤ) * x 2 + (-442 : ℤ) * x 3 + (-419 : ℤ) * x 7 + (-196 : ℤ) * x 13 + (304 : ℤ) * x 21 + (554 : ℤ) * x 25 + (1508 : ℤ) * x 26 + (2349 : ℤ) * x 27 + (3389 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0437 x h
  have r5 := rank_123 x h
  have r6 := rank_144 x h
  have r7 := rank_148 x h
  have r8 := rank5_0936 x h
  have r9 := rank5_0977 x h
  have r10 := rank5_0981 x h
  have r11 := rank5_1014 x h
  linear_combination 26 * r0 + 58 * r1 + 59 * r2 + 41 * r3 + 27 * r4 + 146 * r5 + 26 * r6 + 25 * r7 + 59 * r8 + 26 * r9 + 1 * r10 + 26 * r11

theorem cut5_1434 (x : Coord) (h : Valid x) : (5661632 : ℤ) ≤ (-4249 : ℤ) * x 0 + (-2967 : ℤ) * x 1 + (-1685 : ℤ) * x 2 + (-563 : ℤ) * x 3 + (-605 : ℤ) * x 7 + (171 : ℤ) * x 10 + (274 : ℤ) * x 21 + (563 : ℤ) * x 25 + (1845 : ℤ) * x 26 + (2967 : ℤ) * x 27 + (4249 : ℤ) * x 28 := by
  have r0 := rank5_0042 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_102 x h
  have r4 := rank_113 x h
  have r5 := rank_115 x h
  have r6 := rank5_0289 x h
  have r7 := rank5_0312 x h
  have r8 := rank_123 x h
  have r9 := rank_148 x h
  have r10 := rank_177 x h
  have r11 := rank5_1055 x h
  linear_combination 26 * r0 + 7 * r1 + 119 * r2 + 17 * r3 + 38 * r4 + 26 * r5 + 17 * r6 + 17 * r7 + 160 * r8 + 78 * r9 + 102 * r10 + 34 * r11

theorem cut5_1435 (x : Coord) (h : Valid x) : (7912948 : ℤ) ≤ (-5998 : ℤ) * x 0 + (-4262 : ℤ) * x 1 + (-2526 : ℤ) * x 2 + (-790 : ℤ) * x 3 + (-548 : ℤ) * x 7 + (326 : ℤ) * x 8 + (548 : ℤ) * x 21 + (790 : ℤ) * x 25 + (2526 : ℤ) * x 26 + (4099 : ℤ) * x 27 + (5835 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank5_0593 x h
  have r6 := rank_148 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 26 * r0 + 43 * r1 + 161 * r2 + 155 * r3 + 81 * r4 + 163 * r5 + 78 * r6 + 80 * r7 + 81 * r8

theorem cut5_1436 (x : Coord) (h : Valid x) : (5657988 : ℤ) ≤ (-4249 : ℤ) * x 0 + (-2967 : ℤ) * x 1 + (-1685 : ℤ) * x 2 + (-563 : ℤ) * x 3 + (-434 : ℤ) * x 7 + (-247 : ℤ) * x 18 + (579 : ℤ) * x 21 + (665 : ℤ) * x 25 + (1685 : ℤ) * x 26 + (2967 : ℤ) * x 27 + (4249 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_106 x h
  have r4 := rank_113 x h
  have r5 := rank5_0289 x h
  have r6 := rank5_0290 x h
  have r7 := rank_118 x h
  have r8 := rank_148 x h
  have r9 := rank_187 x h
  have r10 := rank5_1055 x h
  linear_combination 26 * r0 + 7 * r1 + 119 * r2 + 17 * r3 + 64 * r4 + 17 * r5 + 17 * r6 + 160 * r7 + 78 * r8 + 102 * r9 + 34 * r10

theorem cut5_1437 (x : Coord) (h : Valid x) : (5678308 : ℤ) ≤ (-4249 : ℤ) * x 0 + (-2967 : ℤ) * x 1 + (-1845 : ℤ) * x 2 + (-563 : ℤ) * x 3 + (-274 : ℤ) * x 7 + (-247 : ℤ) * x 18 + (579 : ℤ) * x 21 + (665 : ℤ) * x 25 + (1685 : ℤ) * x 26 + (2967 : ℤ) * x 27 + (4249 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_106 x h
  have r4 := rank_113 x h
  have r5 := rank5_0289 x h
  have r6 := rank5_0290 x h
  have r7 := rank_119 x h
  have r8 := rank_148 x h
  have r9 := rank_187 x h
  have r10 := rank5_1055 x h
  linear_combination 26 * r0 + 7 * r1 + 119 * r2 + 17 * r3 + 64 * r4 + 17 * r5 + 17 * r6 + 160 * r7 + 78 * r8 + 102 * r9 + 34 * r10

theorem cut5_1438 (x : Coord) (h : Valid x) : (2795662 : ℤ) ≤ (-2174 : ℤ) * x 0 + (-1538 : ℤ) * x 1 + (-902 : ℤ) * x 2 + (-266 : ℤ) * x 3 + (218 : ℤ) * x 7 + (-123 : ℤ) * x 12 + (-173 : ℤ) * x 21 + (344 : ℤ) * x 25 + (902 : ℤ) * x 26 + (1538 : ℤ) * x 27 + (2174 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank5_0155 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank5_0540 x h
  have r7 := rank_157 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0866 x h
  have r10 := rank5_0971 x h
  linear_combination 26 * r0 + 38 * r1 + 3 * r2 + 19 * r3 + 10 * r4 + 118 * r5 + 7 * r6 + 38 * r7 + 33 * r8 + 19 * r9 + 7 * r10

theorem cut5_1439 (x : Coord) (h : Valid x) : (3181917 : ℤ) ≤ (-2835 : ℤ) * x 0 + (-1919 : ℤ) * x 1 + (-1003 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (424 : ℤ) * x 4 + (-14 : ℤ) * x 7 + (125 : ℤ) * x 21 + (87 : ℤ) * x 25 + (950 : ℤ) * x 26 + (1743 : ℤ) * x 27 + (2581 : ℤ) * x 28 := by
  have r0 := rank5_0008 x h
  have r1 := rank5_0009 x h
  have r2 := rank5_0070 x h
  have r3 := rank5_0092 x h
  have r4 := rank_097 x h
  have r5 := rank_098 x h
  have r6 := rank5_0246 x h
  have r7 := rank_113 x h
  have r8 := rank5_0327 x h
  have r9 := rank5_0453 x h
  have r10 := rank5_0622 x h
  have r11 := rank_165 x h
  have r12 := rank5_0893 x h
  linear_combination 27 * r0 + 26 * r1 + 27 * r2 + 26 * r3 + 62 * r4 + 26 * r5 + 26 * r6 + 11 * r7 + 26 * r8 + 82 * r9 + 52 * r10 + 41 * r11 + 26 * r12


end LeapsInBounds.Proofs.Golomb586Case5Direct
