/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank085
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank086
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1400 (x : Coord) (h : Valid x) : (874485 : ℤ) ≤ (-657 : ℤ) * x 0 + (-465 : ℤ) * x 1 + (-288 : ℤ) * x 2 + (-96 : ℤ) * x 3 + (26 : ℤ) * x 7 + (-20 : ℤ) * x 15 + (-60 : ℤ) * x 21 + (120 : ℤ) * x 25 + (288 : ℤ) * x 26 + (480 : ℤ) * x 27 + (672 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0348 x h
  have r2 := rank5_0478 x h
  have r3 := rank_136 x h
  have r4 := rank5_0634 x h
  have r5 := rank5_0693 x h
  have r6 := rank_173 x h
  have r7 := rank_185 x h
  have r8 := rank_191 x h
  linear_combination 24 * r0 + 4 * r1 + 15 * r2 + 22 * r3 + 5 * r4 + 5 * r5 + 6 * r6 + 10 * r7 + 5 * r8

theorem cut5_1401 (x : Coord) (h : Valid x) : (864099 : ℤ) ≤ (-609 : ℤ) * x 0 + (-417 : ℤ) * x 1 + (-248 : ℤ) * x 2 + (-96 : ℤ) * x 3 + (-121 : ℤ) * x 6 + (-48 : ℤ) * x 7 + (72 : ℤ) * x 21 + (103 : ℤ) * x 25 + (278 : ℤ) * x 26 + (447 : ℤ) * x 27 + (639 : ℤ) * x 28 := by
  have r0 := rank5_0173 x h
  have r1 := rank5_0265 x h
  have r2 := rank5_0267 x h
  have r3 := rank5_0554 x h
  have r4 := rank5_0592 x h
  have r5 := rank5_0759 x h
  have r6 := rank5_0799 x h
  have r7 := rank_191 x h
  have r8 := rank5_1055 x h
  linear_combination 24 * r0 + 23 * r1 + 7 * r2 + 2 * r3 + 6 * r4 + 8 * r5 + 17 * r6 + 7 * r7 + 2 * r8

theorem cut5_1402 (x : Coord) (h : Valid x) : (2468982 : ℤ) ≤ (-1878 : ℤ) * x 0 + (-1302 : ℤ) * x 1 + (-789 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-156 : ℤ) * x 7 + (184 : ℤ) * x 15 + (76 : ℤ) * x 21 + (213 : ℤ) * x 25 + (789 : ℤ) * x 26 + (1300 : ℤ) * x 27 + (1831 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank5_0146 x h
  have r3 := rank_099 x h
  have r4 := rank5_0246 x h
  have r5 := rank_113 x h
  have r6 := rank_124 x h
  have r7 := rank5_0598 x h
  have r8 := rank5_0625 x h
  have r9 := rank5_0671 x h
  have r10 := rank5_0881 x h
  have r11 := rank5_0898 x h
  linear_combination 25 * r0 + 34 * r1 + 23 * r2 + 2 * r3 + 2 * r4 + 37 * r5 + 63 * r6 + 2 * r7 + 43 * r8 + 2 * r9 + 25 * r10 + 30 * r11

theorem cut5_1403 (x : Coord) (h : Valid x) : (2485299 : ℤ) ≤ (-1941 : ℤ) * x 0 + (-1365 : ℤ) * x 1 + (-789 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-30 : ℤ) * x 7 + (184 : ℤ) * x 15 + (76 : ℤ) * x 21 + (213 : ℤ) * x 25 + (789 : ℤ) * x 26 + (1300 : ℤ) * x 27 + (1831 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank5_0146 x h
  have r3 := rank_099 x h
  have r4 := rank5_0246 x h
  have r5 := rank_113 x h
  have r6 := rank_127 x h
  have r7 := rank5_0598 x h
  have r8 := rank5_0625 x h
  have r9 := rank5_0671 x h
  have r10 := rank5_0881 x h
  have r11 := rank5_0898 x h
  linear_combination 25 * r0 + 34 * r1 + 23 * r2 + 2 * r3 + 2 * r4 + 37 * r5 + 63 * r6 + 2 * r7 + 43 * r8 + 2 * r9 + 25 * r10 + 30 * r11

theorem cut5_1404 (x : Coord) (h : Valid x) : (4651636 : ℤ) ≤ (-3450 : ℤ) * x 0 + (-2535 : ℤ) * x 1 + (-1491 : ℤ) * x 2 + (-532 : ℤ) * x 3 + (-259 : ℤ) * x 7 + (206 : ℤ) * x 15 + (421 : ℤ) * x 21 + (472 : ℤ) * x 25 + (1362 : ℤ) * x 26 + (2381 : ℤ) * x 27 + (3425 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_120 x h
  have r6 := rank5_0600 x h
  have r7 := rank5_0681 x h
  have r8 := rank5_0880 x h
  have r9 := rank5_0881 x h
  have r10 := rank5_0927 x h
  have r11 := rank5_1055 x h
  linear_combination 25 * r0 + 35 * r1 + 83 * r2 + 55 * r3 + 12 * r4 + 129 * r5 + 25 * r6 + 50 * r7 + 11 * r8 + 60 * r9 + 25 * r10 + 12 * r11

theorem cut5_1405 (x : Coord) (h : Valid x) : (3772880 : ℤ) ≤ (-2935 : ℤ) * x 0 + (-2075 : ℤ) * x 1 + (-1237 : ℤ) * x 2 + (-477 : ℤ) * x 3 + (151 : ℤ) * x 7 + (175 : ℤ) * x 15 + (86 : ℤ) * x 21 + (399 : ℤ) * x 25 + (1215 : ℤ) * x 26 + (1919 : ℤ) * x 27 + (2779 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank5_0587 x h
  have r6 := rank5_0705 x h
  have r7 := rank_176 x h
  have r8 := rank_181 x h
  have r9 := rank5_0898 x h
  have r10 := rank5_0899 x h
  linear_combination 25 * r0 + 75 * r1 + 20 * r2 + 32 * r3 + 134 * r4 + 22 * r5 + 44 * r6 + 25 * r7 + 22 * r8 + 9 * r9 + 22 * r10

theorem cut5_1406 (x : Coord) (h : Valid x) : (5613761 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-2932 : ℤ) * x 1 + (-1664 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-527 : ℤ) * x 7 + (-100 : ℤ) * x 14 + (627 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0036 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0289 x h
  have r6 := rank_118 x h
  have r7 := rank5_0677 x h
  have r8 := rank_180 x h
  have r9 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 25 * r4 + 9 * r5 + 163 * r6 + 75 * r7 + 102 * r8 + 34 * r9

theorem cut5_1407 (x : Coord) (h : Valid x) : (5594476 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-2932 : ℤ) * x 1 + (-1664 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-552 : ℤ) * x 7 + (136 : ℤ) * x 17 + (416 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_118 x h
  have r6 := rank_148 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1408 (x : Coord) (h : Valid x) : (5615177 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-2932 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-389 : ℤ) * x 7 + (136 : ℤ) * x 17 + (416 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_119 x h
  have r6 := rank_148 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1409 (x : Coord) (h : Valid x) : (5636041 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-3095 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-226 : ℤ) * x 7 + (136 : ℤ) * x 17 + (416 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_120 x h
  have r6 := rank_148 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1410 (x : Coord) (h : Valid x) : (5594476 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-2932 : ℤ) * x 1 + (-1664 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-416 : ℤ) * x 7 + (-136 : ℤ) * x 11 + (552 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_118 x h
  have r6 := rank_148 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1411 (x : Coord) (h : Valid x) : (5615177 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-2932 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-253 : ℤ) * x 7 + (-136 : ℤ) * x 11 + (552 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_119 x h
  have r6 := rank_148 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1412 (x : Coord) (h : Valid x) : (5636041 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-3095 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-90 : ℤ) * x 7 + (-136 : ℤ) * x 11 + (552 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_120 x h
  have r6 := rank_148 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1413 (x : Coord) (h : Valid x) : (5657068 : ℤ) ≤ (-4363 : ℤ) * x 0 + (-3095 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (73 : ℤ) * x 7 + (-136 : ℤ) * x 11 + (552 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1414 (x : Coord) (h : Valid x) : (5607356 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-2959 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-226 : ℤ) * x 7 + (-191 : ℤ) * x 16 + (607 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0289 x h
  have r5 := rank5_0396 x h
  have r6 := rank_120 x h
  have r7 := rank_148 x h
  have r8 := rank_180 x h
  have r9 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 136 * r5 + 27 * r6 + 75 * r7 + 102 * r8 + 34 * r9

theorem cut5_1415 (x : Coord) (h : Valid x) : (5632036 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-3095 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-226 : ℤ) * x 7 + (552 : ℤ) * x 21 + (144 : ℤ) * x 22 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2877 : ℤ) * x 27 + (4111 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank5_0238 x h
  have r4 := rank5_0249 x h
  have r5 := rank_120 x h
  have r6 := rank_148 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1416 (x : Coord) (h : Valid x) : (5638587 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-2932 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-389 : ℤ) * x 7 + (-75 : ℤ) * x 14 + (627 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_119 x h
  have r6 := rank5_0677 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1417 (x : Coord) (h : Valid x) : (5659451 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-3095 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-301 : ℤ) * x 7 + (75 : ℤ) * x 14 + (552 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_120 x h
  have r6 := rank_150 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1418 (x : Coord) (h : Valid x) : (5659451 : ℤ) ≤ (-4200 : ℤ) * x 0 + (-3095 : ℤ) * x 1 + (-1827 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-226 : ℤ) * x 7 + (-75 : ℤ) * x 14 + (627 : ℤ) * x 21 + (559 : ℤ) * x 25 + (1664 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4200 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_120 x h
  have r6 := rank5_0677 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 136 * r2 + 55 * r3 + 34 * r4 + 163 * r5 + 75 * r6 + 102 * r7 + 34 * r8

theorem cut5_1419 (x : Coord) (h : Valid x) : (5790287 : ℤ) ≤ (-4325 : ℤ) * x 0 + (-3017 : ℤ) * x 1 + (-1709 : ℤ) * x 2 + (-579 : ℤ) * x 3 + (-587 : ℤ) * x 7 + (141 : ℤ) * x 17 + (243 : ℤ) * x 21 + (604 : ℤ) * x 25 + (1887 : ℤ) * x 26 + (3017 : ℤ) * x 27 + (4325 : ℤ) * x 28 := by
  have r0 := rank5_0045 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank_180 x h
  have r8 := rank_191 x h
  have r9 := rank5_1055 x h
  linear_combination 25 * r0 + 10 * r1 + 141 * r2 + 55 * r3 + 29 * r4 + 178 * r5 + 75 * r6 + 87 * r7 + 25 * r8 + 29 * r9


end LeapsInBounds.Proofs.Golomb586Case5Direct
