/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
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

theorem cut5_0860 (x : Coord) (h : Valid x) : (1358541 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-90 : ℤ) * x 7 + (-34 : ℤ) * x 18 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_148 x h
  have r5 := rank_185 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0861 (x : Coord) (h : Valid x) : (1364559 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-90 : ℤ) * x 7 + (-34 : ℤ) * x 11 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_148 x h
  have r5 := rank_189 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0862 (x : Coord) (h : Valid x) : (1361372 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-90 : ℤ) * x 7 + (-45 : ℤ) * x 16 + (-63 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank5_0475 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 34 * r3 + 19 * r4 + 15 * r5 + 34 * r6

theorem cut5_0863 (x : Coord) (h : Valid x) : (1067959 : ℤ) ≤ (-817 : ℤ) * x 0 + (-573 : ℤ) * x 1 + (-329 : ℤ) * x 2 + (-107 : ℤ) * x 3 + (82 : ℤ) * x 7 + (-86 : ℤ) * x 9 + (-82 : ℤ) * x 21 + (127 : ℤ) * x 25 + (351 : ℤ) * x 26 + (595 : ℤ) * x 27 + (839 : ℤ) * x 28 := by
  have r0 := rank5_0107 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_157 x h
  have r5 := rank5_0850 x h
  have r6 := rank5_0863 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0864 (x : Coord) (h : Valid x) : (1538117 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-103 : ℤ) * x 21 + (-5 : ℤ) * x 23 + (178 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank5_0107 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0865 (x : Coord) (h : Valid x) : (1538880 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-110 : ℤ) * x 21 + (-5 : ℤ) * x 23 + (185 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank5_0107 x h
  have r1 := rank_097 x h
  have r2 := rank5_0348 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0866 (x : Coord) (h : Valid x) : (895140 : ℤ) ≤ (-665 : ℤ) * x 0 + (-461 : ℤ) * x 1 + (-257 : ℤ) * x 2 + (-87 : ℤ) * x 3 + (5 : ℤ) * x 4 + (-87 : ℤ) * x 7 + (-47 : ℤ) * x 21 + (114 : ℤ) * x 25 + (291 : ℤ) * x 26 + (495 : ℤ) * x 27 + (699 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  have r7 := rank_198 x h
  linear_combination 5 * r0 + 1 * r1 + 22 * r2 + 8 * r3 + 34 * r4 + 10 * r5 + 17 * r6 + 5 * r7

theorem cut5_0867 (x : Coord) (h : Valid x) : (1305240 : ℤ) ≤ (-965 : ℤ) * x 0 + (-671 : ℤ) * x 1 + (-377 : ℤ) * x 2 + (-132 : ℤ) * x 3 + (5 : ℤ) * x 6 + (-122 : ℤ) * x 7 + (-67 : ℤ) * x 21 + (169 : ℤ) * x 25 + (426 : ℤ) * x 26 + (720 : ℤ) * x 27 + (1014 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0299 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 1 * r1 + 32 * r2 + 8 * r3 + 5 * r4 + 49 * r5 + 15 * r6 + 27 * r7 + 5 * r8

theorem cut5_0868 (x : Coord) (h : Valid x) : (1188154 : ℤ) ≤ (-885 : ℤ) * x 0 + (-617 : ℤ) * x 1 + (-349 : ℤ) * x 2 + (-119 : ℤ) * x 3 + (-119 : ℤ) * x 7 + (67 : ℤ) * x 21 + (-15 : ℤ) * x 24 + (148 : ℤ) * x 25 + (387 : ℤ) * x 26 + (617 : ℤ) * x 27 + (885 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0289 x h
  have r6 := rank_123 x h
  have r7 := rank_144 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  have r10 := rank5_1055 x h
  linear_combination 5 * r0 + 2 * r1 + 4 * r2 + 25 * r3 + 11 * r4 + 5 * r5 + 38 * r6 + 15 * r7 + 4 * r8 + 20 * r9 + 5 * r10

theorem cut5_0869 (x : Coord) (h : Valid x) : (1358103 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-123 : ℤ) * x 3 + (-145 : ℤ) * x 7 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (739 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0442 x h
  have r6 := rank5_0458 x h
  have r7 := rank_148 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 16 * r5 + 37 * r6 + 15 * r7 + 29 * r8 + 5 * r9

theorem cut5_0870 (x : Coord) (h : Valid x) : (1361456 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-163 : ℤ) * x 7 + (34 : ℤ) * x 15 + (37 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank5_0918 x h
  have r8 := rank5_0925 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0871 (x : Coord) (h : Valid x) : (1357769 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-144 : ℤ) * x 7 + (15 : ℤ) * x 14 + (37 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_123 x h
  have r6 := rank_150 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0872 (x : Coord) (h : Valid x) : (1357769 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-129 : ℤ) * x 7 + (-15 : ℤ) * x 14 + (52 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_123 x h
  have r6 := rank5_0677 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0873 (x : Coord) (h : Valid x) : (1369140 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-129 : ℤ) * x 7 + (-74 : ℤ) * x 21 + (5 : ℤ) * x 22 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0299 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 6 * r3 + 5 * r4 + 53 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0874 (x : Coord) (h : Valid x) : (1372111 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-168 : ℤ) * x 3 + (-129 : ℤ) * x 7 + (34 : ℤ) * x 17 + (-21 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0458 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  have r7 := rank_192 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 5 * r6 + 29 * r7

theorem cut5_0875 (x : Coord) (h : Valid x) : (1378948 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-168 : ℤ) * x 3 + (-129 : ℤ) * x 7 + (34 : ℤ) * x 17 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  have r7 := rank_192 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 5 * r6 + 29 * r7

theorem cut5_0876 (x : Coord) (h : Valid x) : (1368595 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-129 : ℤ) * x 7 + (5 : ℤ) * x 17 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  have r7 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 29 * r6 + 5 * r7

theorem cut5_0877 (x : Coord) (h : Valid x) : (1369490 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-129 : ℤ) * x 7 + (-74 : ℤ) * x 21 + (5 : ℤ) * x 24 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  have r7 := rank_198 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 29 * r6 + 5 * r7

theorem cut5_0878 (x : Coord) (h : Valid x) : (1367705 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-129 : ℤ) * x 7 + (5 : ℤ) * x 10 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0879 (x : Coord) (h : Valid x) : (1373757 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-129 : ℤ) * x 7 + (39 : ℤ) * x 10 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_190 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
