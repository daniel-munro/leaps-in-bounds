/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case4Direct.Cuts03
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case4Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

theorem cut4_80 (x : Coord) (h : Valid x) : (479244 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-5 : ℤ) * x 10 + (-12 : ℤ) * x 11 + (5 : ℤ) * x 18 + (-27 : ℤ) * x 21 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_142 x h
  have r2 := rank_097 x h
  have r3 := rank_189 x h
  have r4 := rank_113 x h
  linear_combination 19 * r0 + 5 * r1 + 13 * r2 + 12 * r3 + 3 * r4

theorem cut4_81 (x : Coord) (h : Valid x) : (371665 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 11 + (9 : ℤ) * x 17 + (-19 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_192 x h
  have r5 := rank_148 x h
  linear_combination 1 * r0 + 14 * r1 + 10 * r2 + 3 * r3 + 9 * r4 + 4 * r5

theorem cut4_82 (x : Coord) (h : Valid x) : (82727 : ℤ) ≤ (-63 : ℤ) * x 0 + (-45 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-9 : ℤ) * x 3 + (3 : ℤ) * x 7 + (2 : ℤ) * x 11 + (-4 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (-2 : ℤ) * x 21 + (11 : ℤ) * x 25 + (27 : ℤ) * x 26 + (45 : ℤ) * x 27 + (63 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_141 x h
  have r2 := rank_100 x h
  have r3 := rank_102 x h
  have r4 := rank_185 x h
  have r5 := newrank_004 x h
  linear_combination 3 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 2 * r4 + 1 * r5

theorem cut4_83 (x : Coord) (h : Valid x) : (146052 : ℤ) ≤ (-112 : ℤ) * x 0 + (-80 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (10 : ℤ) * x 9 + (-1 : ℤ) * x 11 + (4 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (75 : ℤ) * x 27 + (107 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_189 x h
  have r3 := rank_113 x h
  have r4 := rank_165 x h
  linear_combination 2 * r0 + 4 * r1 + 1 * r2 + 4 * r3 + 5 * r4

theorem cut4_84 (x : Coord) (h : Valid x) : (1546296 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-20 : ℤ) * x 9 + (-33 : ℤ) * x 11 + (-103 : ℤ) * x 21 + (206 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_157 x h
  have r4 := rank_189 x h
  have r5 := rank_113 x h
  linear_combination 5 * r0 + 66 * r1 + 42 * r2 + 20 * r3 + 33 * r4 + 7 * r5

theorem cut4_85 (x : Coord) (h : Valid x) : (512561 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (-9 : ℤ) * x 11 + (15 : ℤ) * x 19 + (-44 : ℤ) * x 21 + (59 : ℤ) * x 25 + (166 : ℤ) * x 26 + (282 : ℤ) * x 27 + (398 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_189 x h
  have r4 := rank_148 x h
  linear_combination 2 * r0 + 25 * r1 + 14 * r2 + 9 * r3 + 8 * r4

theorem cut4_86 (x : Coord) (h : Valid x) : (74781 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-3 : ℤ) * x 11 + (-5 : ℤ) * x 19 + (2 : ℤ) * x 21 + (11 : ℤ) * x 25 + (24 : ℤ) * x 26 + (40 : ℤ) * x 27 + (56 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_189 x h
  have r3 := rank_113 x h
  linear_combination 1 * r0 + 2 * r1 + 3 * r2 + 2 * r3

theorem cut4_87 (x : Coord) (h : Valid x) : (1368257 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (71 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_123 x h
  have r3 := rank_113 x h
  have r4 := rank_192 x h
  have r5 := rank_148 x h
  have r6 := newrank_000 x h
  linear_combination 2 * r0 + 34 * r1 + 53 * r2 + 11 * r3 + 34 * r4 + 15 * r5 + 5 * r6

theorem cut4_88 (x : Coord) (h : Valid x) : (3676185 : ℤ) ≤ (-2700 : ℤ) * x 0 + (-1878 : ℤ) * x 1 + (-1198 : ℤ) * x 2 + (-376 : ℤ) * x 3 + (-184 : ℤ) * x 7 + (-196 : ℤ) * x 21 + (472 : ℤ) * x 25 + (1198 : ℤ) * x 26 + (2020 : ℤ) * x 27 + (2842 : ℤ) * x 28 := by
  have r0 := rank_142 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_185 x h
  have r4 := rank_189 x h
  have r5 := rank_133 x h
  have r6 := rank_113 x h
  have r7 := rank_148 x h
  have r8 := newrank_001 x h
  have r9 := newrank_003 x h
  linear_combination 5 * r0 + 13 * r1 + 86 * r2 + 5 * r3 + 86 * r4 + 142 * r5 + 29 * r6 + 35 * r7 + 5 * r8 + 5 * r9

theorem cut4_89 (x : Coord) (h : Valid x) : (144836 : ℤ) ≤ (-110 : ℤ) * x 0 + (-78 : ℤ) * x 1 + (-46 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (10 : ℤ) * x 9 + (8 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (73 : ℤ) * x 27 + (105 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_189 x h
  have r3 := rank_123 x h
  have r4 := rank_113 x h
  have r5 := rank_165 x h
  linear_combination 3 * r0 + 1 * r1 + 1 * r2 + 2 * r3 + 4 * r4 + 5 * r5

theorem cut4_90 (x : Coord) (h : Valid x) : (1480230 : ℤ) ≤ (-1092 : ℤ) * x 0 + (-746 : ℤ) * x 1 + (-433 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (-95 : ℤ) * x 7 + (-86 : ℤ) * x 9 + (29 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_171 x h
  have r2 := rank_097 x h
  have r3 := rank_157 x h
  have r4 := rank_123 x h
  have r5 := rank_113 x h
  linear_combination 5 * r0 + 33 * r1 + 42 * r2 + 20 * r3 + 66 * r4 + 7 * r5

theorem cut4_91 (x : Coord) (h : Valid x) : (489993 : ℤ) ≤ (-373 : ℤ) * x 0 + (-257 : ℤ) * x 1 + (-141 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (-31 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (33 : ℤ) * x 19 + (6 : ℤ) * x 21 + (50 : ℤ) * x 25 + (166 : ℤ) * x 26 + (248 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_123 x h
  have r3 := rank_148 x h
  have r4 := rank_165 x h
  linear_combination 2 * r0 + 14 * r1 + 25 * r2 + 8 * r3 + 9 * r4

theorem cut4_92 (x : Coord) (h : Valid x) : (73946 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-23 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-7 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (4 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_098 x h
  have r2 := rank_189 x h
  have r3 := rank_123 x h
  have r4 := rank_113 x h
  linear_combination 1 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 2 * r4

theorem cut4_93 (x : Coord) (h : Valid x) : (1199109 : ℤ) ≤ (-893 : ℤ) * x 0 + (-619 : ℤ) * x 1 + (-345 : ℤ) * x 2 + (-133 : ℤ) * x 3 + (-56 : ℤ) * x 7 + (-84 : ℤ) * x 9 + (84 : ℤ) * x 19 + (3 : ℤ) * x 21 + (133 : ℤ) * x 25 + (398 : ℤ) * x 26 + (619 : ℤ) * x 27 + (893 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_142 x h
  have r2 := rank_097 x h
  have r3 := rank_123 x h
  have r4 := rank_148 x h
  have r5 := newrank_010 x h
  have r6 := newrank_005 x h
  linear_combination 1 * r0 + 27 * r1 + 34 * r2 + 53 * r3 + 4 * r4 + 9 * r5 + 9 * r6

theorem cut4_94 (x : Coord) (h : Valid x) : (73597 : ℤ) ≤ (-54 : ℤ) * x 0 + (-38 : ℤ) * x 1 + (-23 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-7 : ℤ) * x 7 + (3 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (4 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_171 x h
  have r1 := rank_098 x h
  have r2 := rank_189 x h
  have r3 := rank_123 x h
  have r4 := rank_113 x h
  linear_combination 1 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 2 * r4

theorem cut4_95 (x : Coord) (h : Valid x) : (486613 : ℤ) ≤ (-364 : ℤ) * x 0 + (-248 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (-31 : ℤ) * x 7 + (-42 : ℤ) * x 9 + (25 : ℤ) * x 19 + (6 : ℤ) * x 21 + (58 : ℤ) * x 25 + (166 : ℤ) * x 26 + (248 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_157 x h
  have r3 := rank_123 x h
  have r4 := newrank_006 x h
  linear_combination 2 * r0 + 14 * r1 + 8 * r2 + 25 * r3 + 9 * r4

theorem cut4_96 (x : Coord) (h : Valid x) : (72025 : ℤ) ≤ (-52 : ℤ) * x 0 + (-36 : ℤ) * x 1 + (-23 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-5 : ℤ) * x 7 + (-1 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_171 x h
  have r1 := rank_097 x h
  have r2 := rank_123 x h
  have r3 := rank_113 x h
  linear_combination 3 * r0 + 2 * r1 + 1 * r2 + 2 * r3

end LeapsInBounds.Proofs.Golomb586Case4Direct
