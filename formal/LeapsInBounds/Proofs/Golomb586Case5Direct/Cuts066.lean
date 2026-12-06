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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank044
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank086
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank124
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank125
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1320 (x : Coord) (h : Valid x) : (1569517 : ℤ) ≤ (-1258 : ℤ) * x 0 + (-838 : ℤ) * x 1 + (-441 : ℤ) * x 2 + (-77 : ℤ) * x 3 + (-92 : ℤ) * x 7 + (-46 : ℤ) * x 21 + (-152 : ℤ) * x 24 + (149 : ℤ) * x 25 + (501 : ℤ) * x 26 + (917 : ℤ) * x 27 + (1337 : ℤ) * x 28 := by
  have r0 := rank5_0013 x h
  have r1 := rank5_0115 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_137 x h
  have r7 := rank_154 x h
  have r8 := rank5_0917 x h
  have r9 := rank_194 x h
  have r10 := rank5_1004 x h
  linear_combination 19 * r0 + 19 * r1 + 24 * r2 + 19 * r3 + 16 * r4 + 37 * r5 + 23 * r6 + 23 * r7 + 11 * r8 + 15 * r9 + 4 * r10

theorem cut5_1321 (x : Coord) (h : Valid x) : (2427511 : ℤ) ≤ (-1861 : ℤ) * x 0 + (-1313 : ℤ) * x 1 + (-787 : ℤ) * x 2 + (-293 : ℤ) * x 3 + (-13 : ℤ) * x 7 + (198 : ℤ) * x 15 + (-60 : ℤ) * x 21 + (234 : ℤ) * x 25 + (765 : ℤ) * x 26 + (1291 : ℤ) * x 27 + (1839 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank5_0146 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank5_0493 x h
  have r6 := rank5_0598 x h
  have r7 := rank5_0672 x h
  have r8 := rank5_0881 x h
  have r9 := rank5_0898 x h
  have r10 := rank5_0899 x h
  have r11 := rank5_0961 x h
  linear_combination 19 * r0 + 40 * r1 + 19 * r2 + 34 * r3 + 42 * r4 + 22 * r5 + 22 * r6 + 22 * r7 + 19 * r8 + 13 * r9 + 5 * r10 + 17 * r11

theorem cut5_1322 (x : Coord) (h : Valid x) : (6244333 : ℤ) ≤ (-4620 : ℤ) * x 0 + (-3232 : ℤ) * x 1 + (-2025 : ℤ) * x 2 + (-688 : ℤ) * x 3 + (-467 : ℤ) * x 7 + (238 : ℤ) * x 17 + (331 : ℤ) * x 21 + (637 : ℤ) * x 25 + (2025 : ℤ) * x 26 + (3232 : ℤ) * x 27 + (4569 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_124 x h
  have r6 := rank_148 x h
  have r7 := rank5_0799 x h
  have r8 := rank5_0831 x h
  have r9 := rank5_0885 x h
  have r10 := rank5_1055 x h
  linear_combination 19 * r0 + 28 * r1 + 136 * r2 + 103 * r3 + 34 * r4 + 130 * r5 + 57 * r6 + 51 * r7 + 51 * r8 + 51 * r9 + 34 * r10

theorem cut5_1323 (x : Coord) (h : Valid x) : (3188351 : ℤ) ≤ (-2465 : ℤ) * x 0 + (-1739 : ℤ) * x 1 + (-1049 : ℤ) * x 2 + (-386 : ℤ) * x 3 + (115 : ℤ) * x 7 + (197 : ℤ) * x 15 + (-177 : ℤ) * x 21 + (327 : ℤ) * x 25 + (1013 : ℤ) * x 26 + (1719 : ℤ) * x 27 + (2445 : ℤ) * x 28 := by
  have r0 := rank5_0061 x h
  have r1 := rank5_0145 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_139 x h
  have r7 := rank5_0587 x h
  have r8 := rank5_0705 x h
  have r9 := rank5_0706 x h
  have r10 := rank5_0881 x h
  have r11 := rank5_0882 x h
  have r12 := rank5_0899 x h
  linear_combination 19 * r0 + 79 * r1 + 4 * r2 + 3 * r3 + 25 * r4 + 98 * r5 + 16 * r6 + 20 * r7 + 24 * r8 + 16 * r9 + 23 * r10 + 16 * r11 + 20 * r12

theorem cut5_1324 (x : Coord) (h : Valid x) : (5580303 : ℤ) ≤ (-4354 : ℤ) * x 0 + (-3072 : ℤ) * x 1 + (-1790 : ℤ) * x 2 + (-525 : ℤ) * x 3 + (340 : ℤ) * x 7 + (-174 : ℤ) * x 17 + (-359 : ℤ) * x 21 + (718 : ℤ) * x 25 + (1790 : ℤ) * x 26 + (3072 : ℤ) * x 27 + (4354 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank5_0690 x h
  have r7 := rank_158 x h
  have r8 := rank_195 x h
  have r9 := rank_196 x h
  linear_combination 19 * r0 + 19 * r1 + 146 * r2 + 34 * r3 + 174 * r4 + 58 * r5 + 58 * r6 + 17 * r7 + 58 * r8 + 58 * r9

theorem cut5_1325 (x : Coord) (h : Valid x) : (5584009 : ℤ) ≤ (-4354 : ℤ) * x 0 + (-3072 : ℤ) * x 1 + (-1790 : ℤ) * x 2 + (-525 : ℤ) * x 3 + (340 : ℤ) * x 7 + (-174 : ℤ) * x 17 + (-393 : ℤ) * x 21 + (752 : ℤ) * x 25 + (1790 : ℤ) * x 26 + (3072 : ℤ) * x 27 + (4354 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank5_0690 x h
  have r7 := rank_158 x h
  have r8 := rank_195 x h
  have r9 := rank_196 x h
  linear_combination 19 * r0 + 19 * r1 + 146 * r2 + 34 * r3 + 174 * r4 + 58 * r5 + 58 * r6 + 17 * r7 + 58 * r8 + 58 * r9

theorem cut5_1326 (x : Coord) (h : Valid x) : (3798572 : ℤ) ≤ (-2886 : ℤ) * x 0 + (-1988 : ℤ) * x 1 + (-1195 : ℤ) * x 2 + (-344 : ℤ) * x 3 + (-83 : ℤ) * x 7 + (-310 : ℤ) * x 20 + (45 : ℤ) * x 21 + (425 : ℤ) * x 25 + (1214 : ℤ) * x 26 + (2112 : ℤ) * x 27 + (3010 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0327 x h
  have r5 := rank5_0648 x h
  have r6 := rank5_0651 x h
  have r7 := rank5_0666 x h
  have r8 := rank_158 x h
  have r9 := rank_185 x h
  linear_combination 19 * r0 + 19 * r1 + 98 * r2 + 56 * r3 + 43 * r4 + 19 * r5 + 43 * r6 + 62 * r7 + 28 * r8 + 62 * r9

theorem cut5_1327 (x : Coord) (h : Valid x) : (3871623 : ℤ) ≤ (-2825 : ℤ) * x 0 + (-1949 : ℤ) * x 1 + (-1243 : ℤ) * x 2 + (-475 : ℤ) * x 3 + (-170 : ℤ) * x 7 + (-339 : ℤ) * x 21 + (167 : ℤ) * x 23 + (477 : ℤ) * x 25 + (1243 : ℤ) * x 26 + (2119 : ℤ) * x 27 + (2995 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0074 x h
  have r2 := rank5_0156 x h
  have r3 := rank_098 x h
  have r4 := rank5_0349 x h
  have r5 := rank5_0359 x h
  have r6 := rank_133 x h
  have r7 := rank_158 x h
  have r8 := rank5_0862 x h
  have r9 := rank_173 x h
  have r10 := rank_177 x h
  have r11 := rank_191 x h
  have r12 := rank_198 x h
  linear_combination 19 * r0 + 36 * r1 + 18 * r2 + 36 * r3 + 3 * r4 + 18 * r5 + 170 * r6 + 53 * r7 + 21 * r8 + 10 * r9 + 18 * r10 + 18 * r11 + 18 * r12

theorem cut5_1328 (x : Coord) (h : Valid x) : (1964949 : ℤ) ≤ (-1569 : ℤ) * x 0 + (-1099 : ℤ) * x 1 + (-629 : ℤ) * x 2 + (-169 : ℤ) * x 3 + (-31 : ℤ) * x 7 + (132 : ℤ) * x 8 + (31 : ℤ) * x 21 + (169 : ℤ) * x 25 + (629 : ℤ) * x 26 + (1033 : ℤ) * x 27 + (1503 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0601 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 19 * r0 + 54 * r1 + 53 * r2 + 66 * r3 + 10 * r4 + 33 * r5

theorem cut5_1329 (x : Coord) (h : Valid x) : (3192384 : ℤ) ≤ (-2493 : ℤ) * x 0 + (-1759 : ℤ) * x 1 + (-1025 : ℤ) * x 2 + (-301 : ℤ) * x 3 + (200 : ℤ) * x 7 + (-99 : ℤ) * x 17 + (-200 : ℤ) * x 21 + (400 : ℤ) * x 25 + (1025 : ℤ) * x 26 + (1759 : ℤ) * x 27 + (2493 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_138 x h
  have r5 := rank5_0690 x h
  have r6 := rank_158 x h
  have r7 := rank_195 x h
  have r8 := rank_196 x h
  linear_combination 19 * r0 + 87 * r1 + 20 * r2 + 99 * r3 + 33 * r4 + 33 * r5 + 10 * r6 + 33 * r7 + 33 * r8

theorem cut5_1330 (x : Coord) (h : Valid x) : (5952462 : ℤ) ≤ (-4545 : ℤ) * x 0 + (-3215 : ℤ) * x 1 + (-1919 : ℤ) * x 2 + (-589 : ℤ) * x 3 + (319 : ℤ) * x 7 + (-493 : ℤ) * x 15 + (-97 : ℤ) * x 21 + (792 : ℤ) * x 25 + (1919 : ℤ) * x 26 + (3249 : ℤ) * x 27 + (4579 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0260 x h
  have r3 := rank5_0276 x h
  have r4 := rank5_0499 x h
  have r5 := rank5_0502 x h
  have r6 := rank5_0533 x h
  have r7 := rank5_0633 x h
  have r8 := rank5_0634 x h
  have r9 := rank5_0730 x h
  have r10 := rank_185 x h
  have r11 := rank_189 x h
  have r12 := rank_191 x h
  have r13 := rank_198 x h
  linear_combination 19 * r0 + 148 * r1 + 27 * r2 + 36 * r3 + 86 * r4 + 114 * r5 + 22 * r6 + 7 * r7 + 25 * r8 + 54 * r9 + 32 * r10 + 41 * r11 + 32 * r12 + 22 * r13

theorem cut5_1331 (x : Coord) (h : Valid x) : (5184849 : ℤ) ≤ (-3907 : ℤ) * x 0 + (-2741 : ℤ) * x 1 + (-1575 : ℤ) * x 2 + (-526 : ℤ) * x 3 + (-499 : ℤ) * x 7 + (368 : ℤ) * x 12 + (-78 : ℤ) * x 21 + (526 : ℤ) * x 25 + (1678 : ℤ) * x 26 + (2794 : ℤ) * x 27 + (3960 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0138 x h
  have r2 := rank5_0184 x h
  have r3 := rank_115 x h
  have r4 := rank5_0473 x h
  have r5 := rank5_0483 x h
  have r6 := rank5_0580 x h
  have r7 := rank_148 x h
  have r8 := rank5_0737 x h
  have r9 := rank_177 x h
  have r10 := rank_180 x h
  linear_combination 19 * r0 + 5 * r1 + 105 * r2 + 125 * r3 + 74 * r4 + 29 * r5 + 50 * r6 + 57 * r7 + 14 * r8 + 31 * r9 + 74 * r10

theorem cut5_1332 (x : Coord) (h : Valid x) : (7830577 : ℤ) ≤ (-5936 : ℤ) * x 0 + (-4156 : ℤ) * x 1 + (-2537 : ℤ) * x 2 + (-757 : ℤ) * x 3 + (-587 : ℤ) * x 7 + (684 : ℤ) * x 12 + (-272 : ℤ) * x 21 + (776 : ℤ) * x 25 + (2537 : ℤ) * x 26 + (4317 : ℤ) * x 27 + (5931 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank5_0184 x h
  have r4 := rank5_0205 x h
  have r5 := rank_115 x h
  have r6 := rank5_0474 x h
  have r7 := rank5_0606 x h
  have r8 := rank5_0607 x h
  have r9 := rank5_0631 x h
  have r10 := rank5_0822 x h
  have r11 := rank_180 x h
  linear_combination 19 * r0 + 19 * r1 + 7 * r2 + 28 * r3 + 133 * r4 + 186 * r5 + 161 * r6 + 38 * r7 + 123 * r8 + 10 * r9 + 5 * r10 + 161 * r11

theorem cut5_1333 (x : Coord) (h : Valid x) : (8879189 : ℤ) ≤ (-6702 : ℤ) * x 0 + (-4670 : ℤ) * x 1 + (-2638 : ℤ) * x 2 + (-883 : ℤ) * x 3 + (187 : ℤ) * x 6 + (-799 : ℤ) * x 7 + (248 : ℤ) * x 21 + (970 : ℤ) * x 25 + (2915 : ℤ) * x 26 + (4670 : ℤ) * x 27 + (6702 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_098 x h
  have r3 := rank_104 x h
  have r4 := rank_113 x h
  have r5 := rank5_0299 x h
  have r6 := rank5_0300 x h
  have r7 := rank5_0431 x h
  have r8 := rank_123 x h
  have r9 := rank_148 x h
  have r10 := rank_150 x h
  have r11 := rank_177 x h
  have r12 := rank_191 x h
  have r13 := rank5_0993 x h
  have r14 := rank5_1055 x h
  linear_combination 19 * r0 + 19 * r1 + 80 * r2 + 113 * r3 + 108 * r4 + 62 * r5 + 6 * r6 + 6 * r7 + 271 * r8 + 121 * r9 + 6 * r10 + 131 * r11 + 62 * r12 + 6 * r13 + 6 * r14

theorem cut5_1334 (x : Coord) (h : Valid x) : (4166573 : ℤ) ≤ (-3158 : ℤ) * x 0 + (-2180 : ℤ) * x 1 + (-1296 : ℤ) * x 2 + (-395 : ℤ) * x 3 + (-100 : ℤ) * x 7 + (-330 : ℤ) * x 20 + (43 : ℤ) * x 21 + (480 : ℤ) * x 25 + (1334 : ℤ) * x 26 + (2312 : ℤ) * x 27 + (3290 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0327 x h
  have r5 := rank5_0648 x h
  have r6 := rank5_0651 x h
  have r7 := rank5_0666 x h
  have r8 := rank_158 x h
  have r9 := rank_185 x h
  linear_combination 19 * r0 + 19 * r1 + 108 * r2 + 78 * r3 + 28 * r4 + 38 * r5 + 28 * r6 + 66 * r7 + 39 * r8 + 66 * r9

theorem cut5_1335 (x : Coord) (h : Valid x) : (2404272 : ℤ) ≤ (-1816 : ℤ) * x 0 + (-1278 : ℤ) * x 1 + (-740 : ℤ) * x 2 + (-263 : ℤ) * x 3 + (99 : ℤ) * x 7 + (-227 : ℤ) * x 8 + (182 : ℤ) * x 21 + (283 : ℤ) * x 25 + (769 : ℤ) * x 26 + (1227 : ℤ) * x 27 + (1764 : ℤ) * x 28 := by
  have r0 := rank5_0099 x h
  have r1 := rank5_0156 x h
  have r2 := rank5_0171 x h
  have r3 := rank5_0193 x h
  have r4 := rank5_0292 x h
  have r5 := rank5_0335 x h
  have r6 := rank_127 x h
  have r7 := rank5_0608 x h
  have r8 := rank5_0641 x h
  have r9 := rank5_0648 x h
  have r10 := rank5_0650 x h
  have r11 := rank_177 x h
  have r12 := rank_180 x h
  have r13 := rank5_0984 x h
  have r14 := rank5_1055 x h
  linear_combination 19 * r0 + 33 * r1 + 10 * r2 + 7 * r3 + 28 * r4 + 5 * r5 + 80 * r6 + 1 * r7 + 6 * r8 + 17 * r9 + 5 * r10 + 2 * r11 + 16 * r12 + 33 * r13 + 7 * r14

theorem cut5_1336 (x : Coord) (h : Valid x) : (808963 : ℤ) ≤ (-605 : ℤ) * x 0 + (-421 : ℤ) * x 1 + (-237 : ℤ) * x 2 + (-91 : ℤ) * x 3 + (-63 : ℤ) * x 7 + (54 : ℤ) * x 21 + (-32 : ℤ) * x 23 + (94 : ℤ) * x 25 + (275 : ℤ) * x 26 + (421 : ℤ) * x 27 + (605 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0369 x h
  have r4 := rank_123 x h
  have r5 := rank5_0771 x h
  have r6 := rank_180 x h
  have r7 := rank_191 x h
  have r8 := rank5_1048 x h
  linear_combination 19 * r0 + 4 * r1 + 25 * r2 + 1 * r3 + 8 * r4 + 30 * r5 + 2 * r6 + 2 * r7 + 1 * r8

theorem cut5_1337 (x : Coord) (h : Valid x) : (7701685 : ℤ) ≤ (-5649 : ℤ) * x 0 + (-3929 : ℤ) * x 1 + (-2276 : ℤ) * x 2 + (-800 : ℤ) * x 3 + (-680 : ℤ) * x 7 + (-436 : ℤ) * x 15 + (436 : ℤ) * x 21 + (1102 : ℤ) * x 25 + (2520 : ℤ) * x 26 + (3996 : ℤ) * x 27 + (5716 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank5_0225 x h
  have r4 := rank5_0266 x h
  have r5 := rank5_0278 x h
  have r6 := rank5_0438 x h
  have r7 := rank_123 x h
  have r8 := rank5_0649 x h
  have r9 := rank_142 x h
  have r10 := rank5_0734 x h
  have r11 := rank_191 x h
  linear_combination 20 * r0 + 8 * r1 + 122 * r2 + 60 * r3 + 30 * r4 + 74 * r5 + 242 * r6 + 2 * r7 + 37 * r8 + 23 * r9 + 60 * r10 + 182 * r11

theorem cut5_1338 (x : Coord) (h : Valid x) : (3780987 : ℤ) ≤ (-2889 : ℤ) * x 0 + (-1997 : ℤ) * x 1 + (-1105 : ℤ) * x 2 + (-323 : ℤ) * x 3 + (-327 : ℤ) * x 7 + (268 : ℤ) * x 21 + (-123 : ℤ) * x 24 + (395 : ℤ) * x 25 + (1215 : ℤ) * x 26 + (1997 : ℤ) * x 27 + (2889 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank5_0045 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_101 x h
  have r5 := rank_113 x h
  have r6 := rank5_0289 x h
  have r7 := rank_123 x h
  have r8 := rank_144 x h
  have r9 := rank_194 x h
  have r10 := rank5_1055 x h
  linear_combination 20 * r0 + 21 * r1 + 2 * r2 + 72 * r3 + 17 * r4 + 47 * r5 + 17 * r6 + 110 * r7 + 51 * r8 + 72 * r9 + 17 * r10

theorem cut5_1339 (x : Coord) (h : Valid x) : (4845921 : ℤ) ≤ (-3667 : ℤ) * x 0 + (-2539 : ℤ) * x 1 + (-1512 : ℤ) * x 2 + (-424 : ℤ) * x 3 + (-184 : ℤ) * x 7 + (-322 : ℤ) * x 20 + (74 : ℤ) * x 21 + (534 : ℤ) * x 25 + (1552 : ℤ) * x 26 + (2680 : ℤ) * x 27 + (3808 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0648 x h
  have r6 := rank5_0666 x h
  have r7 := rank_148 x h
  have r8 := rank_185 x h
  have r9 := rank_189 x h
  linear_combination 20 * r0 + 20 * r1 + 76 * r2 + 50 * r3 + 128 * r4 + 40 * r5 + 101 * r6 + 39 * r7 + 40 * r8 + 50 * r9


end LeapsInBounds.Proofs.Golomb586Case5Direct
