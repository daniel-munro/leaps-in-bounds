/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case4Direct.Cuts00
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case4Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

theorem cut4_20 (x : Coord) (h : Valid x) : (75589 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-3 : ℤ) * x 11 + (3 : ℤ) * x 17 + (-5 : ℤ) * x 19 + (4 : ℤ) * x 21 + (11 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_127 x h
  have r2 := rank_113 x h
  have r3 := rank_192 x h
  linear_combination 2 * r0 + 1 * r1 + 2 * r2 + 3 * r3

theorem cut4_21 (x : Coord) (h : Valid x) : (72580 : ℤ) ≤ (-53 : ℤ) * x 0 + (-37 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (-1 : ℤ) * x 9 + (-2 : ℤ) * x 17 + (-5 : ℤ) * x 19 + (6 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_171 x h
  have r1 := rank_100 x h
  have r2 := rank_127 x h
  have r3 := rank_113 x h
  linear_combination 3 * r0 + 2 * r1 + 1 * r2 + 2 * r3

theorem cut4_22 (x : Coord) (h : Valid x) : (1368257 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-71 : ℤ) * x 7 + (124 : ℤ) * x 21 + (173 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank_119 x h
  have r4 := rank_192 x h
  have r5 := rank_148 x h
  have r6 := newrank_000 x h
  linear_combination 2 * r0 + 34 * r1 + 11 * r2 + 53 * r3 + 34 * r4 + 15 * r5 + 5 * r6

theorem cut4_23 (x : Coord) (h : Valid x) : (145534 : ℤ) ≤ (-110 : ℤ) * x 0 + (-78 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-9 : ℤ) * x 7 + (10 : ℤ) * x 9 + (9 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (73 : ℤ) * x 27 + (105 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_124 x h
  have r3 := rank_113 x h
  have r4 := rank_192 x h
  have r5 := rank_165 x h
  linear_combination 3 * r0 + 1 * r1 + 2 * r2 + 4 * r3 + 1 * r4 + 5 * r5

theorem cut4_24 (x : Coord) (h : Valid x) : (142954 : ℤ) ≤ (-105 : ℤ) * x 0 + (-73 : ℤ) * x 1 + (-43 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-9 : ℤ) * x 7 + (-5 : ℤ) * x 9 + (9 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (73 : ℤ) * x 27 + (105 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_124 x h
  have r3 := rank_113 x h
  have r4 := rank_192 x h
  have r5 := newrank_006 x h
  linear_combination 3 * r0 + 1 * r1 + 2 * r2 + 4 * r3 + 1 * r4 + 5 * r5

theorem cut4_25 (x : Coord) (h : Valid x) : (373368 : ℤ) ≤ (-276 : ℤ) * x 0 + (-195 : ℤ) * x 1 + (-126 : ℤ) * x 2 + (-38 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (-18 : ℤ) * x 9 + (25 : ℤ) * x 19 + (6 : ℤ) * x 21 + (38 : ℤ) * x 25 + (126 : ℤ) * x 26 + (188 : ℤ) * x 27 + (276 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_124 x h
  have r2 := rank_148 x h
  have r3 := rank_164 x h
  have r4 := newrank_000 x h
  linear_combination 10 * r0 + 19 * r1 + 6 * r2 + 7 * r3 + 2 * r4

theorem cut4_26 (x : Coord) (h : Valid x) : (74783 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-4 : ℤ) * x 19 + (6 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (54 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_124 x h
  have r2 := rank_113 x h
  have r3 := rank_192 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 1 * r1 + 2 * r2 + 2 * r3 + 1 * r4

theorem cut4_27 (x : Coord) (h : Valid x) : (372164 : ℤ) ≤ (-276 : ℤ) * x 0 + (-188 : ℤ) * x 1 + (-126 : ℤ) * x 2 + (-38 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (-25 : ℤ) * x 9 + (25 : ℤ) * x 19 + (6 : ℤ) * x 21 + (38 : ℤ) * x 25 + (126 : ℤ) * x 26 + (188 : ℤ) * x 27 + (276 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_124 x h
  have r2 := rank_148 x h
  have r3 := newrank_007 x h
  have r4 := newrank_000 x h
  linear_combination 10 * r0 + 19 * r1 + 6 * r2 + 7 * r3 + 2 * r4

theorem cut4_28 (x : Coord) (h : Valid x) : (74264 : ℤ) ≤ (-54 : ℤ) * x 0 + (-38 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (3 : ℤ) * x 9 + (-3 : ℤ) * x 19 + (6 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (38 : ℤ) * x 27 + (54 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_124 x h
  have r2 := rank_113 x h
  have r3 := rank_192 x h
  have r4 := newrank_007 x h
  linear_combination 2 * r0 + 1 * r1 + 2 * r2 + 2 * r3 + 1 * r4

theorem cut4_29 (x : Coord) (h : Valid x) : (74436 : ℤ) ≤ (-54 : ℤ) * x 0 + (-38 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (3 : ℤ) * x 9 + (-4 : ℤ) * x 19 + (6 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (54 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_124 x h
  have r2 := rank_113 x h
  have r3 := rank_192 x h
  have r4 := newrank_008 x h
  linear_combination 2 * r0 + 1 * r1 + 2 * r2 + 2 * r3 + 1 * r4

theorem cut4_30 (x : Coord) (h : Valid x) : (143809 : ℤ) ≤ (-105 : ℤ) * x 0 + (-73 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-9 : ℤ) * x 7 + (9 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (73 : ℤ) * x 27 + (105 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_124 x h
  have r3 := rank_113 x h
  have r4 := rank_192 x h
  have r5 := newrank_007 x h
  linear_combination 3 * r0 + 1 * r1 + 2 * r2 + 4 * r3 + 1 * r4 + 5 * r5

theorem cut4_31 (x : Coord) (h : Valid x) : (143553 : ℤ) ≤ (-105 : ℤ) * x 0 + (-73 : ℤ) * x 1 + (-46 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (9 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (73 : ℤ) * x 27 + (105 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_123 x h
  have r3 := rank_113 x h
  have r4 := rank_192 x h
  have r5 := newrank_007 x h
  linear_combination 3 * r0 + 1 * r1 + 2 * r2 + 4 * r3 + 1 * r4 + 5 * r5

theorem cut4_32 (x : Coord) (h : Valid x) : (478963 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (22 : ℤ) * x 7 + (-27 : ℤ) * x 21 + (62 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_142 x h
  have r2 := rank_173 x h
  have r3 := rank_097 x h
  have r4 := rank_098 x h
  have r5 := rank_185 x h
  have r6 := rank_190 x h
  have r7 := rank_113 x h
  linear_combination 19 * r0 + 5 * r1 + 2 * r2 + 8 * r3 + 5 * r4 + 5 * r5 + 5 * r6 + 3 * r7

theorem cut4_33 (x : Coord) (h : Valid x) : (2307845 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (54 : ℤ) * x 7 + (63 : ℤ) * x 11 + (-122 : ℤ) * x 21 + (242 : ℤ) * x 25 + (751 : ℤ) * x 26 + (1265 : ℤ) * x 27 + (1779 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_136 x h
  have r2 := rank_142 x h
  have r3 := rank_173 x h
  have r4 := rank_098 x h
  have r5 := rank_185 x h
  have r6 := rank_113 x h
  have r7 := rank_148 x h
  linear_combination 5 * r0 + 89 * r1 + 5 * r2 + 52 * r3 + 63 * r4 + 5 * r5 + 18 * r6 + 20 * r7

theorem cut4_34 (x : Coord) (h : Valid x) : (368452 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 11 + (-19 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_189 x h
  have r4 := rank_113 x h
  have r5 := rank_148 x h
  linear_combination 1 * r0 + 14 * r1 + 10 * r2 + 9 * r3 + 3 * r4 + 4 * r5

theorem cut4_35 (x : Coord) (h : Valid x) : (1389365 : ℤ) ≤ (-1070 : ℤ) * x 0 + (-762 : ℤ) * x 1 + (-454 : ℤ) * x 2 + (-146 : ℤ) * x 3 + (-18 : ℤ) * x 7 + (45 : ℤ) * x 9 + (38 : ℤ) * x 11 + (-20 : ℤ) * x 21 + (146 : ℤ) * x 25 + (454 : ℤ) * x 26 + (762 : ℤ) * x 27 + (1025 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_148 x h
  have r5 := rank_167 x h
  linear_combination 2 * r0 + 37 * r1 + 38 * r2 + 24 * r3 + 8 * r4 + 45 * r5

theorem cut4_36 (x : Coord) (h : Valid x) : (1538175 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (61 : ℤ) * x 7 + (-20 : ℤ) * x 9 + (42 : ℤ) * x 11 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_173 x h
  have r3 := rank_098 x h
  have r4 := rank_157 x h
  have r5 := rank_113 x h
  linear_combination 5 * r0 + 66 * r1 + 33 * r2 + 42 * r3 + 20 * r4 + 7 * r5

theorem cut4_37 (x : Coord) (h : Valid x) : (510560 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (30 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (14 : ℤ) * x 11 + (15 : ℤ) * x 19 + (-44 : ℤ) * x 21 + (50 : ℤ) * x 25 + (166 : ℤ) * x 26 + (282 : ℤ) * x 27 + (398 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_173 x h
  have r3 := rank_098 x h
  have r4 := rank_148 x h
  linear_combination 2 * r0 + 25 * r1 + 9 * r2 + 14 * r3 + 8 * r4

theorem cut4_38 (x : Coord) (h : Valid x) : (73890 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (5 : ℤ) * x 9 + (2 : ℤ) * x 11 + (-5 : ℤ) * x 19 + (2 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (40 : ℤ) * x 27 + (56 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_173 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  linear_combination 1 * r0 + 3 * r1 + 2 * r2 + 2 * r3

theorem cut4_39 (x : Coord) (h : Valid x) : (73017 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (5 : ℤ) * x 9 + (2 : ℤ) * x 11 + (2 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (38 : ℤ) * x 27 + (53 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_165 x h
  have r4 := rank_167 x h
  linear_combination 1 * r0 + 2 * r1 + 2 * r2 + 2 * r3 + 1 * r4

end LeapsInBounds.Proofs.Golomb586Case4Direct
