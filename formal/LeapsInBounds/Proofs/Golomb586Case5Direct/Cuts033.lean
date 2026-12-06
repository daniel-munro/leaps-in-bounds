/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank086
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0660 (x : Coord) (h : Valid x) : (2670347 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (-126 : ℤ) * x 7 + (72 : ℤ) * x 11 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0661 (x : Coord) (h : Valid x) : (2702163 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (106 : ℤ) * x 7 + (72 : ℤ) * x 11 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_098 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0662 (x : Coord) (h : Valid x) : (2700855 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-183 : ℤ) * x 21 + (-72 : ℤ) * x 22 + (380 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank5_0210 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0663 (x : Coord) (h : Valid x) : (2702163 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-195 : ℤ) * x 21 + (-72 : ℤ) * x 22 + (392 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank5_0210 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0664 (x : Coord) (h : Valid x) : (3933003 : ℤ) ≤ (-2895 : ℤ) * x 0 + (-2015 : ℤ) * x 1 + (-1285 : ℤ) * x 2 + (-405 : ℤ) * x 3 + (-109 : ℤ) * x 7 + (-140 : ℤ) * x 17 + (-214 : ℤ) * x 21 + (568 : ℤ) * x 25 + (1285 : ℤ) * x 26 + (2165 : ℤ) * x 27 + (3045 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0213 x h
  have r4 := rank_111 x h
  have r5 := rank5_0351 x h
  have r6 := rank_133 x h
  have r7 := rank_141 x h
  have r8 := rank5_0639 x h
  have r9 := rank_185 x h
  have r10 := rank_189 x h
  have r11 := rank_196 x h
  linear_combination 5 * r0 + 5 * r1 + 78 * r2 + 17 * r3 + 9 * r4 + 35 * r5 + 150 * r6 + 9 * r7 + 35 * r8 + 44 * r9 + 18 * r10 + 35 * r11

theorem cut5_0665 (x : Coord) (h : Valid x) : (3165331 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-205 : ℤ) * x 7 + (-79 : ℤ) * x 18 + (-169 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_185 x h
  linear_combination 5 * r0 + 5 * r1 + 86 * r2 + 26 * r3 + 123 * r4 + 35 * r5 + 79 * r6

theorem cut5_0666 (x : Coord) (h : Valid x) : (3179314 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-205 : ℤ) * x 7 + (-79 : ℤ) * x 11 + (-169 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 86 * r2 + 26 * r3 + 123 * r4 + 35 * r5 + 79 * r6

theorem cut5_0667 (x : Coord) (h : Valid x) : (3181321 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-82 : ℤ) * x 7 + (-79 : ℤ) * x 18 + (-169 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank_185 x h
  linear_combination 5 * r0 + 5 * r1 + 86 * r2 + 26 * r3 + 123 * r4 + 35 * r5 + 79 * r6

theorem cut5_0668 (x : Coord) (h : Valid x) : (3195304 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-82 : ℤ) * x 7 + (-79 : ℤ) * x 11 + (-169 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 86 * r2 + 26 * r3 + 123 * r4 + 35 * r5 + 79 * r6

theorem cut5_0669 (x : Coord) (h : Valid x) : (3213670 : ℤ) ≤ (-2478 : ℤ) * x 0 + (-1760 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (164 : ℤ) * x 7 + (-79 : ℤ) * x 18 + (-169 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_148 x h
  have r6 := rank_185 x h
  linear_combination 5 * r0 + 5 * r1 + 86 * r2 + 26 * r3 + 123 * r4 + 35 * r5 + 79 * r6

theorem cut5_0670 (x : Coord) (h : Valid x) : (3227653 : ℤ) ≤ (-2478 : ℤ) * x 0 + (-1760 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (164 : ℤ) * x 7 + (-79 : ℤ) * x 11 + (-169 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 86 * r2 + 26 * r3 + 123 * r4 + 35 * r5 + 79 * r6

theorem cut5_0671 (x : Coord) (h : Valid x) : (3205296 : ℤ) ≤ (-2478 : ℤ) * x 0 + (-1760 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (164 : ℤ) * x 7 + (-35 : ℤ) * x 19 + (-169 : ℤ) * x 21 + (364 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_157 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 86 * r2 + 26 * r3 + 123 * r4 + 35 * r5 + 79 * r6

theorem cut5_0672 (x : Coord) (h : Valid x) : (3208130 : ℤ) ≤ (-2478 : ℤ) * x 0 + (-1760 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (164 : ℤ) * x 7 + (-35 : ℤ) * x 19 + (-195 : ℤ) * x 21 + (390 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_157 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 86 * r2 + 26 * r3 + 123 * r4 + 35 * r5 + 79 * r6

theorem cut5_0673 (x : Coord) (h : Valid x) : (5514519 : ℤ) ≤ (-4242 : ℤ) * x 0 + (-3020 : ℤ) * x 1 + (-1798 : ℤ) * x 2 + (-611 : ℤ) * x 3 + (381 : ℤ) * x 7 + (-70 : ℤ) * x 10 + (-386 : ℤ) * x 21 + (686 : ℤ) * x 25 + (1798 : ℤ) * x 26 + (3020 : ℤ) * x 27 + (4242 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank5_0693 x h
  have r7 := rank5_0699 x h
  have r8 := rank_173 x h
  have r9 := rank_185 x h
  linear_combination 5 * r0 + 5 * r1 + 149 * r2 + 19 * r3 + 207 * r4 + 35 * r5 + 35 * r6 + 35 * r7 + 86 * r8 + 35 * r9

theorem cut5_0674 (x : Coord) (h : Valid x) : (2696015 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (-152 : ℤ) * x 7 + (40 : ℤ) * x 14 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank5_0147 x h
  have r3 := rank_097 x h
  have r4 := rank_098 x h
  have r5 := rank_113 x h
  have r6 := rank_133 x h
  have r7 := rank5_0703 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  linear_combination 5 * r0 + 5 * r1 + 5 * r2 + 9 * r3 + 58 * r4 + 12 * r5 + 116 * r6 + 35 * r7 + 53 * r8 + 5 * r9

theorem cut5_0675 (x : Coord) (h : Valid x) : (2692657 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (133 : ℤ) * x 7 + (98 : ℤ) * x 14 + (-236 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank5_0147 x h
  have r3 := rank_097 x h
  have r4 := rank_098 x h
  have r5 := rank5_0256 x h
  have r6 := rank_113 x h
  have r7 := rank_136 x h
  have r8 := rank5_0703 x h
  have r9 := rank5_0846 x h
  have r10 := rank_180 x h
  linear_combination 5 * r0 + 5 * r1 + 5 * r2 + 62 * r3 + 5 * r4 + 5 * r5 + 7 * r6 + 116 * r7 + 35 * r8 + 53 * r9 + 5 * r10

theorem cut5_0676 (x : Coord) (h : Valid x) : (3187560 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-289 : ℤ) * x 7 + (-164 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_101 x h
  have r5 := rank_113 x h
  have r6 := rank5_0483 x h
  have r7 := rank_148 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 74 * r3 + 5 * r4 + 26 * r5 + 123 * r6 + 35 * r7 + 74 * r8 + 5 * r9

theorem cut5_0677 (x : Coord) (h : Valid x) : (3261892 : ℤ) ≤ (-2478 : ℤ) * x 0 + (-1760 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-398 : ℤ) * x 3 + (80 : ℤ) * x 7 + (79 : ℤ) * x 17 + (-169 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  have r8 := rank_192 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 26 * r4 + 123 * r5 + 35 * r6 + 5 * r7 + 74 * r8

theorem cut5_0678 (x : Coord) (h : Valid x) : (3676195 : ℤ) ≤ (-2700 : ℤ) * x 0 + (-1878 : ℤ) * x 1 + (-1056 : ℤ) * x 2 + (-376 : ℤ) * x 3 + (-468 : ℤ) * x 7 + (142 : ℤ) * x 13 + (-196 : ℤ) * x 21 + (472 : ℤ) * x 25 + (1198 : ℤ) * x 26 + (2020 : ℤ) * x 27 + (2842 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0469 x h
  have r6 := rank5_0486 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 8 * r2 + 91 * r3 + 29 * r4 + 5 * r5 + 137 * r6 + 5 * r7 + 35 * r8 + 91 * r9

theorem cut5_0679 (x : Coord) (h : Valid x) : (3676840 : ℤ) ≤ (-2700 : ℤ) * x 0 + (-1878 : ℤ) * x 1 + (-1056 : ℤ) * x 2 + (-376 : ℤ) * x 3 + (-473 : ℤ) * x 7 + (147 : ℤ) * x 13 + (-196 : ℤ) * x 21 + (472 : ℤ) * x 25 + (1198 : ℤ) * x 26 + (2020 : ℤ) * x 27 + (2842 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0470 x h
  have r6 := rank5_0486 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 8 * r2 + 91 * r3 + 29 * r4 + 5 * r5 + 137 * r6 + 5 * r7 + 35 * r8 + 91 * r9


end LeapsInBounds.Proofs.Golomb586Case5Direct
