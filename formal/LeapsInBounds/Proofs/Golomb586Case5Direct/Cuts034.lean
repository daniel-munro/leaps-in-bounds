/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank101
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0680 (x : Coord) (h : Valid x) : (3657725 : ℤ) ≤ (-2700 : ℤ) * x 0 + (-1878 : ℤ) * x 1 + (-1056 : ℤ) * x 2 + (-376 : ℤ) * x 3 + (-326 : ℤ) * x 7 + (-196 : ℤ) * x 21 + (472 : ℤ) * x 25 + (1198 : ℤ) * x 26 + (2020 : ℤ) * x 27 + (2842 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_185 x h
  have r9 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 13 * r2 + 86 * r3 + 29 * r4 + 142 * r5 + 5 * r6 + 35 * r7 + 5 * r8 + 86 * r9

theorem cut5_0681 (x : Coord) (h : Valid x) : (2718241 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (179 : ℤ) * x 13 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0258 x h
  have r5 := rank_113 x h
  have r6 := rank5_0472 x h
  have r7 := rank5_0488 x h
  have r8 := rank_158 x h
  have r9 := rank_177 x h
  have r10 := rank_180 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 5 * r4 + 7 * r5 + 58 * r6 + 58 * r7 + 35 * r8 + 53 * r9 + 5 * r10

theorem cut5_0682 (x : Coord) (h : Valid x) : (2685079 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (-117 : ℤ) * x 7 + (-188 : ℤ) * x 21 + (77 : ℤ) * x 22 + (313 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1473 : ℤ) * x 27 + (2079 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0238 x h
  have r5 := rank5_0351 x h
  have r6 := rank_133 x h
  have r7 := rank_158 x h
  have r8 := rank_177 x h
  have r9 := rank_180 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 7 * r4 + 5 * r5 + 116 * r6 + 35 * r7 + 53 * r8 + 5 * r9

theorem cut5_0683 (x : Coord) (h : Valid x) : (2717855 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (115 : ℤ) * x 7 + (-195 : ℤ) * x 21 + (63 : ℤ) * x 22 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0348 x h
  have r5 := rank5_0351 x h
  have r6 := rank_136 x h
  have r7 := rank_158 x h
  have r8 := rank_177 x h
  have r9 := rank_180 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 7 * r4 + 5 * r5 + 116 * r6 + 35 * r7 + 53 * r8 + 5 * r9

theorem cut5_0684 (x : Coord) (h : Valid x) : (3169696 : ℤ) ≤ (-2394 : ℤ) * x 0 + (-1700 : ℤ) * x 1 + (-1006 : ℤ) * x 2 + (-419 : ℤ) * x 3 + (135 : ℤ) * x 7 + (-279 : ℤ) * x 21 + (139 : ℤ) * x 24 + (424 : ℤ) * x 25 + (1006 : ℤ) * x 26 + (1700 : ℤ) * x 27 + (2394 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank5_0201 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank5_0699 x h
  have r7 := rank_158 x h
  have r8 := rank5_0949 x h
  linear_combination 5 * r0 + 5 * r1 + 16 * r2 + 67 * r3 + 13 * r4 + 134 * r5 + 5 * r6 + 35 * r7 + 67 * r8

theorem cut5_0685 (x : Coord) (h : Valid x) : (3171113 : ℤ) ≤ (-2394 : ℤ) * x 0 + (-1700 : ℤ) * x 1 + (-1006 : ℤ) * x 2 + (-419 : ℤ) * x 3 + (135 : ℤ) * x 7 + (-292 : ℤ) * x 21 + (139 : ℤ) * x 24 + (437 : ℤ) * x 25 + (1006 : ℤ) * x 26 + (1700 : ℤ) * x 27 + (2394 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank5_0201 x h
  have r4 := rank5_0348 x h
  have r5 := rank_136 x h
  have r6 := rank5_0699 x h
  have r7 := rank_158 x h
  have r8 := rank5_0949 x h
  linear_combination 5 * r0 + 5 * r1 + 16 * r2 + 67 * r3 + 13 * r4 + 134 * r5 + 5 * r6 + 35 * r7 + 67 * r8

theorem cut5_0686 (x : Coord) (h : Valid x) : (2738064 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-356 : ℤ) * x 3 + (120 : ℤ) * x 7 + (58 : ℤ) * x 17 + (-183 : ℤ) * x 21 + (361 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank_175 x h
  have r8 := rank_192 x h
  linear_combination 5 * r0 + 5 * r1 + 19 * r2 + 53 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 5 * r7 + 53 * r8

theorem cut5_0687 (x : Coord) (h : Valid x) : (2699485 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (168 : ℤ) * x 7 + (5 : ℤ) * x 17 + (-195 : ℤ) * x 21 + (325 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0348 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank_173 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 5 * r1 + 67 * r2 + 5 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 53 * r7 + 5 * r8

theorem cut5_0688 (x : Coord) (h : Valid x) : (2696410 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (173 : ℤ) * x 7 + (5 : ℤ) * x 10 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0689 (x : Coord) (h : Valid x) : (3208300 : ℤ) ≤ (-2478 : ℤ) * x 0 + (-1760 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-359 : ℤ) * x 3 + (159 : ℤ) * x 7 + (40 : ℤ) * x 9 + (-195 : ℤ) * x 21 + (355 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank_147 x h
  have r7 := rank_149 x h
  have r8 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 86 * r2 + 26 * r3 + 118 * r4 + 5 * r5 + 5 * r6 + 30 * r7 + 79 * r8

theorem cut5_0690 (x : Coord) (h : Valid x) : (3588374 : ℤ) ≤ (-2700 : ℤ) * x 0 + (-1878 : ℤ) * x 1 + (-1056 : ℤ) * x 2 + (-376 : ℤ) * x 3 + (-240 : ℤ) * x 7 + (182 : ℤ) * x 19 + (-196 : ℤ) * x 21 + (386 : ℤ) * x 25 + (1198 : ℤ) * x 26 + (1929 : ℤ) * x 27 + (2751 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_165 x h
  have r8 := rank5_0810 x h
  linear_combination 5 * r0 + 5 * r1 + 99 * r2 + 29 * r3 + 142 * r4 + 5 * r5 + 35 * r6 + 86 * r7 + 5 * r8

theorem cut5_0691 (x : Coord) (h : Valid x) : (3658817 : ℤ) ≤ (-2700 : ℤ) * x 0 + (-1878 : ℤ) * x 1 + (-1056 : ℤ) * x 2 + (-376 : ℤ) * x 3 + (-339 : ℤ) * x 7 + (13 : ℤ) * x 11 + (-196 : ℤ) * x 21 + (472 : ℤ) * x 25 + (1198 : ℤ) * x 26 + (2020 : ℤ) * x 27 + (2842 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_185 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 99 * r2 + 29 * r3 + 142 * r4 + 5 * r5 + 35 * r6 + 5 * r7 + 86 * r8

theorem cut5_0692 (x : Coord) (h : Valid x) : (3628459 : ℤ) ≤ (-2700 : ℤ) * x 0 + (-1878 : ℤ) * x 1 + (-1056 : ℤ) * x 2 + (-376 : ℤ) * x 3 + (-339 : ℤ) * x 7 + (99 : ℤ) * x 11 + (-196 : ℤ) * x 21 + (386 : ℤ) * x 25 + (1198 : ℤ) * x 26 + (2020 : ℤ) * x 27 + (2842 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_173 x h
  have r8 := rank_185 x h
  linear_combination 5 * r0 + 5 * r1 + 99 * r2 + 29 * r3 + 142 * r4 + 5 * r5 + 35 * r6 + 86 * r7 + 5 * r8

theorem cut5_0693 (x : Coord) (h : Valid x) : (3646919 : ℤ) ≤ (-2700 : ℤ) * x 0 + (-1878 : ℤ) * x 1 + (-1198 : ℤ) * x 2 + (-376 : ℤ) * x 3 + (-197 : ℤ) * x 7 + (99 : ℤ) * x 11 + (-196 : ℤ) * x 21 + (386 : ℤ) * x 25 + (1198 : ℤ) * x 26 + (2020 : ℤ) * x 27 + (2842 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_173 x h
  have r8 := rank_185 x h
  linear_combination 5 * r0 + 5 * r1 + 99 * r2 + 29 * r3 + 142 * r4 + 5 * r5 + 35 * r6 + 86 * r7 + 5 * r8

theorem cut5_0694 (x : Coord) (h : Valid x) : (1263455 : ℤ) ≤ (-1039 : ℤ) * x 0 + (-715 : ℤ) * x 1 + (-391 : ℤ) * x 2 + (-109 : ℤ) * x 3 + (95 : ℤ) * x 4 + (10 : ℤ) * x 7 + (-90 : ℤ) * x 21 + (94 : ℤ) * x 25 + (391 : ℤ) * x 26 + (715 : ℤ) * x 27 + (1039 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_094 x h
  have r2 := rank5_0109 x h
  have r3 := rank5_0200 x h
  have r4 := rank5_0201 x h
  have r5 := rank_113 x h
  have r6 := rank_136 x h
  have r7 := rank_139 x h
  have r8 := rank_147 x h
  have r9 := rank5_0949 x h
  linear_combination 5 * r0 + 15 * r1 + 5 * r2 + 11 * r3 + 22 * r4 + 18 * r5 + 24 * r6 + 20 * r7 + 20 * r8 + 22 * r9

theorem cut5_0695 (x : Coord) (h : Valid x) : (1051923 : ℤ) ≤ (-790 : ℤ) * x 0 + (-546 : ℤ) * x 1 + (-302 : ℤ) * x 2 + (-122 : ℤ) * x 3 + (-70 : ℤ) * x 7 + (64 : ℤ) * x 19 + (-82 : ℤ) * x 21 + (107 : ℤ) * x 25 + (351 : ℤ) * x 26 + (573 : ℤ) * x 27 + (817 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_149 x h
  have r5 := rank5_0772 x h
  have r6 := rank_165 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0696 (x : Coord) (h : Valid x) : (1054497 : ℤ) ≤ (-790 : ℤ) * x 0 + (-546 : ℤ) * x 1 + (-351 : ℤ) * x 2 + (-122 : ℤ) * x 3 + (-21 : ℤ) * x 7 + (86 : ℤ) * x 19 + (-82 : ℤ) * x 21 + (107 : ℤ) * x 25 + (329 : ℤ) * x 26 + (573 : ℤ) * x 27 + (817 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_149 x h
  have r5 := rank5_0747 x h
  have r6 := rank5_0760 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0697 (x : Coord) (h : Valid x) : (1057438 : ℤ) ≤ (-790 : ℤ) * x 0 + (-546 : ℤ) * x 1 + (-351 : ℤ) * x 2 + (-122 : ℤ) * x 3 + (-21 : ℤ) * x 7 + (69 : ℤ) * x 19 + (-82 : ℤ) * x 21 + (107 : ℤ) * x 25 + (346 : ℤ) * x 26 + (573 : ℤ) * x 27 + (817 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_149 x h
  have r5 := rank5_0747 x h
  have r6 := rank_165 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0698 (x : Coord) (h : Valid x) : (1058293 : ℤ) ≤ (-790 : ℤ) * x 0 + (-546 : ℤ) * x 1 + (-351 : ℤ) * x 2 + (-122 : ℤ) * x 3 + (-21 : ℤ) * x 7 + (64 : ℤ) * x 19 + (-82 : ℤ) * x 21 + (107 : ℤ) * x 25 + (351 : ℤ) * x 26 + (573 : ℤ) * x 27 + (817 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_149 x h
  have r5 := rank5_0772 x h
  have r6 := rank_165 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0699 (x : Coord) (h : Valid x) : (1070325 : ℤ) ≤ (-839 : ℤ) * x 0 + (-595 : ℤ) * x 1 + (-351 : ℤ) * x 2 + (-122 : ℤ) * x 3 + (77 : ℤ) * x 7 + (69 : ℤ) * x 19 + (-82 : ℤ) * x 21 + (107 : ℤ) * x 25 + (346 : ℤ) * x 26 + (573 : ℤ) * x 27 + (817 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank5_0747 x h
  have r6 := rank_165 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
