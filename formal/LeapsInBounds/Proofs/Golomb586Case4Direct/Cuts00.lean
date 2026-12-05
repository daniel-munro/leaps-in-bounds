/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case4Direct.Ranks00
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case4Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

theorem cut4_0 (x : Coord) (h : Valid x) : (362772 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (196 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_173 x h
  have r2 := rank_097 x h
  have r3 := rank_127 x h
  have r4 := rank_131 x h
  have r5 := rank_113 x h
  have r6 := rank_148 x h
  linear_combination 1 * r0 + 9 * r1 + 10 * r2 + 5 * r3 + 9 * r4 + 3 * r5 + 4 * r6

theorem cut4_1 (x : Coord) (h : Valid x) : (723699 : ℤ) ≤ (-538 : ℤ) * x 0 + (-374 : ℤ) * x 1 + (-219 : ℤ) * x 2 + (-74 : ℤ) * x 3 + (-55 : ℤ) * x 7 + (92 : ℤ) * x 25 + (238 : ℤ) * x 26 + (383 : ℤ) * x 27 + (547 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_189 x h
  have r4 := rank_123 x h
  have r5 := rank_133 x h
  have r6 := rank_113 x h
  have r7 := rank_148 x h
  linear_combination 2 * r0 + 2 * r1 + 18 * r2 + 18 * r3 + 19 * r4 + 9 * r5 + 6 * r6 + 8 * r7

theorem cut4_2 (x : Coord) (h : Valid x) : (361593 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 21 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_173 x h
  have r2 := rank_097 x h
  have r3 := rank_127 x h
  have r4 := rank_113 x h
  have r5 := rank_148 x h
  linear_combination 1 * r0 + 9 * r1 + 10 * r2 + 14 * r3 + 3 * r4 + 4 * r5

theorem cut4_3 (x : Coord) (h : Valid x) : (1537827 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_173 x h
  have r3 := rank_097 x h
  have r4 := rank_158 x h
  have r5 := rank_113 x h
  linear_combination 5 * r0 + 66 * r1 + 33 * r2 + 42 * r3 + 20 * r4 + 7 * r5

theorem cut4_4 (x : Coord) (h : Valid x) : (1376442 : ℤ) ≤ (-1070 : ℤ) * x 0 + (-762 : ℤ) * x 1 + (-454 : ℤ) * x 2 + (-146 : ℤ) * x 3 + (20 : ℤ) * x 7 + (45 : ℤ) * x 9 + (54 : ℤ) * x 21 + (146 : ℤ) * x 25 + (454 : ℤ) * x 26 + (725 : ℤ) * x 27 + (988 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_113 x h
  have r4 := rank_148 x h
  have r5 := rank_167 x h
  linear_combination 2 * r0 + 38 * r1 + 37 * r2 + 24 * r3 + 8 * r4 + 45 * r5

theorem cut4_5 (x : Coord) (h : Valid x) : (1517289 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-20 : ℤ) * x 9 + (29 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_173 x h
  have r2 := rank_097 x h
  have r3 := rank_157 x h
  have r4 := rank_127 x h
  have r5 := rank_113 x h
  linear_combination 5 * r0 + 33 * r1 + 42 * r2 + 20 * r3 + 66 * r4 + 7 * r5

theorem cut4_6 (x : Coord) (h : Valid x) : (501234 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (24 : ℤ) * x 19 + (6 : ℤ) * x 21 + (50 : ℤ) * x 25 + (166 : ℤ) * x 26 + (257 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_148 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 14 * r1 + 25 * r2 + 8 * r3 + 9 * r4

theorem cut4_7 (x : Coord) (h : Valid x) : (73459 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_113 x h
  linear_combination 3 * r0 + 2 * r1 + 1 * r2 + 2 * r3

theorem cut4_8 (x : Coord) (h : Valid x) : (502809 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (15 : ℤ) * x 19 + (6 : ℤ) * x 21 + (50 : ℤ) * x 25 + (166 : ℤ) * x 26 + (257 : ℤ) * x 27 + (373 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_173 x h
  have r2 := rank_097 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  linear_combination 2 * r0 + 9 * r1 + 14 * r2 + 25 * r3 + 8 * r4

theorem cut4_9 (x : Coord) (h : Valid x) : (504073 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (7 : ℤ) * x 19 + (6 : ℤ) * x 21 + (58 : ℤ) * x 25 + (166 : ℤ) * x 26 + (257 : ℤ) * x 27 + (373 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_173 x h
  have r2 := rank_097 x h
  have r3 := rank_157 x h
  have r4 := rank_127 x h
  linear_combination 2 * r0 + 9 * r1 + 14 * r2 + 8 * r3 + 25 * r4

theorem cut4_10 (x : Coord) (h : Valid x) : (369504 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (10 : ℤ) * x 7 + (18 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_127 x h
  have r4 := rank_113 x h
  have r5 := rank_192 x h
  have r6 := rank_148 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 14 * r3 + 3 * r4 + 9 * r5 + 4 * r6

theorem cut4_11 (x : Coord) (h : Valid x) : (72586 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (37 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_127 x h
  have r2 := rank_113 x h
  have r3 := rank_165 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 1 * r1 + 2 * r2 + 2 * r3 + 1 * r4

theorem cut4_12 (x : Coord) (h : Valid x) : (1505772 : ℤ) ≤ (-1158 : ℤ) * x 0 + (-812 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-86 : ℤ) * x 9 + (29 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_171 x h
  have r2 := rank_097 x h
  have r3 := rank_157 x h
  have r4 := rank_127 x h
  have r5 := rank_113 x h
  linear_combination 5 * r0 + 33 * r1 + 42 * r2 + 20 * r3 + 66 * r4 + 7 * r5

theorem cut4_13 (x : Coord) (h : Valid x) : (499668 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (33 : ℤ) * x 19 + (6 : ℤ) * x 21 + (50 : ℤ) * x 25 + (166 : ℤ) * x 26 + (248 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_148 x h
  have r4 := rank_165 x h
  linear_combination 2 * r0 + 14 * r1 + 25 * r2 + 8 * r3 + 9 * r4

theorem cut4_14 (x : Coord) (h : Valid x) : (75217 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (6 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_101 x h
  have r2 := rank_127 x h
  have r3 := rank_113 x h
  have r4 := rank_192 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 2 * r3 + 2 * r4

theorem cut4_15 (x : Coord) (h : Valid x) : (661944 : ℤ) ≤ (-514 : ℤ) * x 0 + (-366 : ℤ) * x 1 + (-218 : ℤ) * x 2 + (-79 : ℤ) * x 3 + (58 : ℤ) * x 7 + (-30 : ℤ) * x 9 + (30 : ℤ) * x 19 + (12 : ℤ) * x 21 + (79 : ℤ) * x 25 + (218 : ℤ) * x 26 + (331 : ℤ) * x 27 + (479 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_142 x h
  have r2 := rank_097 x h
  have r3 := rank_127 x h
  have r4 := rank_107 x h
  have r5 := rank_192 x h
  have r6 := rank_148 x h
  linear_combination 1 * r0 + 9 * r1 + 7 * r2 + 35 * r3 + 9 * r4 + 9 * r5 + 4 * r6

theorem cut4_16 (x : Coord) (h : Valid x) : (662576 : ℤ) ≤ (-514 : ℤ) * x 0 + (-366 : ℤ) * x 1 + (-218 : ℤ) * x 2 + (-79 : ℤ) * x 3 + (58 : ℤ) * x 7 + (-30 : ℤ) * x 9 + (26 : ℤ) * x 19 + (12 : ℤ) * x 21 + (83 : ℤ) * x 25 + (218 : ℤ) * x 26 + (331 : ℤ) * x 27 + (479 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_142 x h
  have r2 := rank_097 x h
  have r3 := rank_157 x h
  have r4 := rank_127 x h
  have r5 := rank_107 x h
  have r6 := rank_192 x h
  linear_combination 1 * r0 + 9 * r1 + 7 * r2 + 4 * r3 + 35 * r4 + 9 * r5 + 9 * r6

theorem cut4_17 (x : Coord) (h : Valid x) : (72412 : ℤ) ≤ (-53 : ℤ) * x 0 + (-37 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (-1 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_171 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_113 x h
  linear_combination 3 * r0 + 2 * r1 + 1 * r2 + 2 * r3

theorem cut4_18 (x : Coord) (h : Valid x) : (72580 : ℤ) ≤ (-53 : ℤ) * x 0 + (-37 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (-1 : ℤ) * x 9 + (2 : ℤ) * x 11 + (-5 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_171 x h
  have r1 := rank_098 x h
  have r2 := rank_127 x h
  have r3 := rank_113 x h
  linear_combination 3 * r0 + 2 * r1 + 1 * r2 + 2 * r3

theorem cut4_19 (x : Coord) (h : Valid x) : (74698 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (3 : ℤ) * x 9 + (-2 : ℤ) * x 11 + (-5 : ℤ) * x 19 + (6 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_171 x h
  have r1 := rank_100 x h
  have r2 := rank_127 x h
  have r3 := rank_113 x h
  have r4 := rank_192 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 2 * r3 + 2 * r4

end LeapsInBounds.Proofs.Golomb586Case4Direct
