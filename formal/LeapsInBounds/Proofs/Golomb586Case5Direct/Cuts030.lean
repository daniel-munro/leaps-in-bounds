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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0600 (x : Coord) (h : Valid x) : (963349 : ℤ) ≤ (-750 : ℤ) * x 0 + (-530 : ℤ) * x 1 + (-316 : ℤ) * x 2 + (-121 : ℤ) * x 3 + (27 : ℤ) * x 7 + (66 : ℤ) * x 15 + (18 : ℤ) * x 21 + (97 : ℤ) * x 25 + (310 : ℤ) * x 26 + (492 : ℤ) * x 27 + (707 : ℤ) * x 28 := by
  have r0 := rank5_0061 x h
  have r1 := rank5_0145 x h
  have r2 := rank5_0241 x h
  have r3 := rank_113 x h
  have r4 := rank5_0269 x h
  have r5 := rank_127 x h
  have r6 := rank5_0587 x h
  have r7 := rank5_0672 x h
  have r8 := rank5_0705 x h
  have r9 := rank5_0881 x h
  have r10 := rank5_0898 x h
  have r11 := rank5_0899 x h
  linear_combination 5 * r0 + 25 * r1 + 5 * r2 + 1 * r3 + 5 * r4 + 32 * r5 + 6 * r6 + 5 * r7 + 7 * r8 + 11 * r9 + 2 * r10 + 6 * r11

theorem cut5_0601 (x : Coord) (h : Valid x) : (1742037 : ℤ) ≤ (-1359 : ℤ) * x 0 + (-965 : ℤ) * x 1 + (-571 : ℤ) * x 2 + (-182 : ℤ) * x 3 + (74 : ℤ) * x 7 + (65 : ℤ) * x 12 + (-97 : ℤ) * x 21 + (182 : ℤ) * x 25 + (571 : ℤ) * x 26 + (965 : ℤ) * x 27 + (1317 : ℤ) * x 28 := by
  have r0 := rank5_0064 x h
  have r1 := rank_097 x h
  have r2 := rank_115 x h
  have r3 := rank_136 x h
  have r4 := rank_148 x h
  have r5 := rank5_0704 x h
  have r6 := rank5_0822 x h
  linear_combination 5 * r0 + 48 * r1 + 13 * r2 + 69 * r3 + 15 * r4 + 5 * r5 + 42 * r6

theorem cut5_0602 (x : Coord) (h : Valid x) : (2697767 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-10 : ℤ) * x 13 + (-183 : ℤ) * x 21 + (318 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0066 x h
  have r1 := rank5_0104 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 48 * r6 + 10 * r7

theorem cut5_0603 (x : Coord) (h : Valid x) : (2697600 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-5 : ℤ) * x 13 + (-195 : ℤ) * x 21 + (325 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0066 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 53 * r6 + 5 * r7

theorem cut5_0604 (x : Coord) (h : Valid x) : (1541097 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-15 : ℤ) * x 13 + (-93 : ℤ) * x 21 + (178 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank5_0067 x h
  have r1 := rank5_0153 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank_173 x h
  have r8 := rank5_0936 x h
  linear_combination 5 * r0 + 5 * r1 + 32 * r2 + 5 * r3 + 7 * r4 + 66 * r5 + 20 * r6 + 28 * r7 + 5 * r8

theorem cut5_0605 (x : Coord) (h : Valid x) : (1539577 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-163 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-25 : ℤ) * x 13 + (-103 : ℤ) * x 21 + (188 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank5_0067 x h
  have r1 := rank5_0153 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank5_0528 x h
  have r6 := rank_156 x h
  have r7 := rank5_0710 x h
  have r8 := rank_173 x h
  have r9 := rank_189 x h
  linear_combination 5 * r0 + 10 * r1 + 32 * r2 + 7 * r3 + 56 * r4 + 10 * r5 + 10 * r6 + 10 * r7 + 28 * r8 + 5 * r9

theorem cut5_0606 (x : Coord) (h : Valid x) : (1356720 : ℤ) ≤ (-1051 : ℤ) * x 0 + (-745 : ℤ) * x 1 + (-439 : ℤ) * x 2 + (-143 : ℤ) * x 3 + (16 : ℤ) * x 7 + (67 : ℤ) * x 11 + (-68 : ℤ) * x 21 + (133 : ℤ) * x 25 + (439 : ℤ) * x 26 + (745 : ℤ) * x 27 + (1046 : ℤ) * x 28 := by
  have r0 := rank5_0068 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0512 x h
  have r5 := rank5_0660 x h
  have r6 := rank5_0661 x h
  have r7 := rank_148 x h
  have r8 := rank_167 x h
  have r9 := rank_173 x h
  have r10 := rank5_0869 x h
  linear_combination 5 * r0 + 37 * r1 + 12 * r2 + 46 * r3 + 5 * r4 + 5 * r5 + 5 * r6 + 5 * r7 + 5 * r8 + 18 * r9 + 10 * r10

theorem cut5_0607 (x : Coord) (h : Valid x) : (294552 : ℤ) ≤ (-234 : ℤ) * x 0 + (-162 : ℤ) * x 1 + (-90 : ℤ) * x 2 + (-35 : ℤ) * x 3 + (-3 : ℤ) * x 7 + (25 : ℤ) * x 8 + (-14 : ℤ) * x 21 + (31 : ℤ) * x 25 + (90 : ℤ) * x 26 + (160 : ℤ) * x 27 + (232 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_093 x h
  have r2 := rank5_0138 x h
  have r3 := rank_113 x h
  have r4 := rank5_0514 x h
  have r5 := rank5_0593 x h
  have r6 := rank5_0601 x h
  have r7 := rank_158 x h
  have r8 := rank5_0711 x h
  have r9 := rank_185 x h
  linear_combination 5 * r0 + 1 * r1 + 6 * r2 + 4 * r3 + 5 * r4 + 1 * r5 + 1 * r6 + 7 * r7 + 5 * r8 + 1 * r9

theorem cut5_0608 (x : Coord) (h : Valid x) : (1367130 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (-74 : ℤ) * x 21 + (5 : ℤ) * x 23 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0609 (x : Coord) (h : Valid x) : (957440 : ℤ) ≤ (-784 : ℤ) * x 0 + (-540 : ℤ) * x 1 + (-296 : ℤ) * x 2 + (-84 : ℤ) * x 3 + (70 : ℤ) * x 4 + (5 : ℤ) * x 7 + (-70 : ℤ) * x 21 + (79 : ℤ) * x 25 + (296 : ℤ) * x 26 + (540 : ℤ) * x 27 + (784 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_093 x h
  have r2 := rank5_0109 x h
  have r3 := rank5_0200 x h
  have r4 := rank5_0201 x h
  have r5 := rank_113 x h
  have r6 := rank_136 x h
  have r7 := rank_139 x h
  have r8 := rank_147 x h
  have r9 := rank5_0949 x h
  linear_combination 5 * r0 + 5 * r1 + 10 * r2 + 6 * r3 + 17 * r4 + 13 * r5 + 19 * r6 + 15 * r7 + 15 * r8 + 17 * r9

theorem cut5_0610 (x : Coord) (h : Valid x) : (3191480 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-284 : ℤ) * x 7 + (-35 : ℤ) * x 19 + (-169 : ℤ) * x 21 + (443 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_157 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 26 * r4 + 123 * r5 + 35 * r6 + 79 * r7

theorem cut5_0611 (x : Coord) (h : Valid x) : (3207470 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-161 : ℤ) * x 7 + (-35 : ℤ) * x 19 + (-169 : ℤ) * x 21 + (443 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_157 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 26 * r4 + 123 * r5 + 35 * r6 + 79 * r7

theorem cut5_0612 (x : Coord) (h : Valid x) : (3213035 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-161 : ℤ) * x 7 + (-70 : ℤ) * x 19 + (-169 : ℤ) * x 21 + (443 : ℤ) * x 25 + (1077 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank5_0762 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 26 * r4 + 123 * r5 + 35 * r6 + 79 * r7

theorem cut5_0613 (x : Coord) (h : Valid x) : (3198323 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-284 : ℤ) * x 7 + (-112 : ℤ) * x 17 + (-83 : ℤ) * x 21 + (434 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_110 x h
  have r5 := rank5_0299 x h
  have r6 := rank5_0483 x h
  have r7 := rank_148 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 53 * r3 + 26 * r4 + 26 * r5 + 123 * r6 + 35 * r7 + 79 * r8

theorem cut5_0614 (x : Coord) (h : Valid x) : (2670050 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-758 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-228 : ℤ) * x 7 + (-70 : ℤ) * x 14 + (-148 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0480 x h
  have r6 := rank5_0483 x h
  have r7 := rank_161 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 12 * r4 + 35 * r5 + 81 * r6 + 35 * r7 + 58 * r8

theorem cut5_0615 (x : Coord) (h : Valid x) : (2669000 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-758 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-228 : ℤ) * x 7 + (-35 : ℤ) * x 9 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_157 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 58 * r7

theorem cut5_0616 (x : Coord) (h : Valid x) : (2680165 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-758 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (-263 : ℤ) * x 7 + (35 : ℤ) * x 14 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank5_0703 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 58 * r7

theorem cut5_0617 (x : Coord) (h : Valid x) : (2709887 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (120 : ℤ) * x 7 + (58 : ℤ) * x 18 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 58 * r7

theorem cut5_0618 (x : Coord) (h : Valid x) : (2735581 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (4 : ℤ) * x 7 + (116 : ℤ) * x 13 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0488 x h
  have r6 := rank_158 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 58 * r7

theorem cut5_0619 (x : Coord) (h : Valid x) : (2711195 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (120 : ℤ) * x 7 + (58 : ℤ) * x 18 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0348 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 58 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
