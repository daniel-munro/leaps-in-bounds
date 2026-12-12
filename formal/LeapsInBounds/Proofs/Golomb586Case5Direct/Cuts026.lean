/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0520 (x : Coord) (h : Valid x) : (1184182 : ℤ) ≤ (-913 : ℤ) * x 0 + (-645 : ℤ) * x 1 + (-387 : ℤ) * x 2 + (-119 : ℤ) * x 3 + (39 : ℤ) * x 7 + (-55 : ℤ) * x 19 + (37 : ℤ) * x 21 + (134 : ℤ) * x 25 + (397 : ℤ) * x 26 + (622 : ℤ) * x 27 + (890 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_139 x h
  have r6 := rank5_0762 x h
  have r7 := rank5_0851 x h
  have r8 := rank5_0853 x h
  have r9 := rank_173 x h
  have r10 := rank_194 x h
  linear_combination 5 * r0 + 26 * r1 + 5 * r2 + 16 * r3 + 33 * r4 + 5 * r5 + 10 * r6 + 5 * r7 + 5 * r8 + 19 * r9 + 5 * r10

theorem cut5_0521 (x : Coord) (h : Valid x) : (1352417 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (74 : ℤ) * x 7 + (-10 : ℤ) * x 12 + (95 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank5_0862 x h
  have r7 := rank_173 x h
  have r8 := rank_175 x h
  linear_combination 5 * r0 + 31 * r1 + 5 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 5 * r6 + 24 * r7 + 5 * r8

theorem cut5_0522 (x : Coord) (h : Valid x) : (1354441 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-134 : ℤ) * x 7 + (37 : ℤ) * x 21 + (34 : ℤ) * x 22 + (149 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0042 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_104 x h
  have r4 := rank_113 x h
  have r5 := rank5_0299 x h
  have r6 := rank5_0300 x h
  have r7 := rank_123 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  have r10 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 10 * r2 + 24 * r3 + 1 * r4 + 5 * r5 + 5 * r6 + 53 * r7 + 15 * r8 + 24 * r9 + 10 * r10

theorem cut5_0523 (x : Coord) (h : Valid x) : (969462 : ℤ) ≤ (-748 : ℤ) * x 0 + (-530 : ℤ) * x 1 + (-312 : ℤ) * x 2 + (-128 : ℤ) * x 3 + (-18 : ℤ) * x 7 + (83 : ℤ) * x 13 + (64 : ℤ) * x 21 + (109 : ℤ) * x 25 + (293 : ℤ) * x 26 + (488 : ℤ) * x 27 + (699 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank5_0235 x h
  have r5 := rank5_0243 x h
  have r6 := rank5_0390 x h
  have r7 := rank5_0445 x h
  have r8 := rank5_0714 x h
  have r9 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 11 * r2 + 8 * r3 + 4 * r4 + 7 * r5 + 19 * r6 + 19 * r7 + 15 * r8 + 19 * r9

theorem cut5_0524 (x : Coord) (h : Valid x) : (1072756 : ℤ) ≤ (-832 : ℤ) * x 0 + (-590 : ℤ) * x 1 + (-348 : ℤ) * x 2 + (-140 : ℤ) * x 3 + (24 : ℤ) * x 7 + (34 : ℤ) * x 13 + (102 : ℤ) * x 21 + (117 : ℤ) * x 25 + (306 : ℤ) * x 26 + (548 : ℤ) * x 27 + (779 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0388 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank5_0714 x h
  have r8 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 23 * r2 + 11 * r3 + 23 * r4 + 19 * r5 + 4 * r6 + 11 * r7 + 23 * r8

theorem cut5_0525 (x : Coord) (h : Valid x) : (1358916 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (69 : ℤ) * x 7 + (-53 : ℤ) * x 15 + (143 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0400 x h
  have r5 := rank5_0408 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 34 * r4 + 19 * r5 + 15 * r6 + 34 * r7

theorem cut5_0526 (x : Coord) (h : Valid x) : (1357053 : ℤ) ≤ (-1029 : ℤ) * x 0 + (-721 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (1 : ℤ) * x 7 + (-87 : ℤ) * x 15 + (158 : ℤ) * x 21 + (139 : ℤ) * x 25 + (413 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0405 x h
  have r5 := rank5_0451 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 34 * r4 + 19 * r5 + 15 * r6 + 34 * r7

theorem cut5_0527 (x : Coord) (h : Valid x) : (1358916 : ℤ) ≤ (-1029 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (35 : ℤ) * x 7 + (-87 : ℤ) * x 15 + (177 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0406 x h
  have r5 := rank5_0408 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 34 * r4 + 19 * r5 + 15 * r6 + 34 * r7

theorem cut5_0528 (x : Coord) (h : Valid x) : (1365791 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (69 : ℤ) * x 7 + (-87 : ℤ) * x 15 + (158 : ℤ) * x 21 + (139 : ℤ) * x 25 + (413 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0407 x h
  have r5 := rank5_0451 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 34 * r4 + 19 * r5 + 15 * r6 + 34 * r7

theorem cut5_0529 (x : Coord) (h : Valid x) : (1360832 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (69 : ℤ) * x 7 + (-34 : ℤ) * x 10 + (124 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_175 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0530 (x : Coord) (h : Valid x) : (1378988 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (69 : ℤ) * x 7 + (-34 : ℤ) * x 11 + (124 : ℤ) * x 21 + (173 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_192 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0531 (x : Coord) (h : Valid x) : (1369220 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (54 : ℤ) * x 7 + (15 : ℤ) * x 14 + (124 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_150 x h
  have r6 := rank_176 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0532 (x : Coord) (h : Valid x) : (1385878 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (69 : ℤ) * x 7 + (-34 : ℤ) * x 11 + (71 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank_192 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0533 (x : Coord) (h : Valid x) : (1371406 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (35 : ℤ) * x 7 + (34 : ℤ) * x 13 + (124 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0388 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 34 * r4 + 19 * r5 + 15 * r6 + 34 * r7

theorem cut5_0534 (x : Coord) (h : Valid x) : (1353569 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-105 : ℤ) * x 3 + (-158 : ℤ) * x 7 + (-34 : ℤ) * x 15 + (71 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0437 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 34 * r4 + 19 * r5 + 15 * r6 + 34 * r7

theorem cut5_0535 (x : Coord) (h : Valid x) : (1357853 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (-34 : ℤ) * x 15 + (71 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0438 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 34 * r4 + 19 * r5 + 15 * r6 + 34 * r7

theorem cut5_0536 (x : Coord) (h : Valid x) : (1368955 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-18 : ℤ) * x 7 + (34 : ℤ) * x 18 + (124 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_120 x h
  have r5 := rank_148 x h
  have r6 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0537 (x : Coord) (h : Valid x) : (1369740 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (35 : ℤ) * x 7 + (34 : ℤ) * x 11 + (124 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_176 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0538 (x : Coord) (h : Valid x) : (1375792 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (35 : ℤ) * x 7 + (34 : ℤ) * x 18 + (124 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0539 (x : Coord) (h : Valid x) : (1362171 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (-34 : ℤ) * x 10 + (71 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
