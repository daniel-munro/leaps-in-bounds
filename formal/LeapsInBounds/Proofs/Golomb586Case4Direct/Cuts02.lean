/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case4Direct.Cuts01
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case4Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

theorem cut4_40 (x : Coord) (h : Valid x) : (508985 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (30 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (14 : ℤ) * x 11 + (24 : ℤ) * x 19 + (-44 : ℤ) * x 21 + (50 : ℤ) * x 25 + (166 : ℤ) * x 26 + (282 : ℤ) * x 27 + (389 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_098 x h
  have r3 := rank_148 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 25 * r1 + 14 * r2 + 8 * r3 + 9 * r4

theorem cut4_41 (x : Coord) (h : Valid x) : (511824 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (30 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (14 : ℤ) * x 11 + (7 : ℤ) * x 19 + (-44 : ℤ) * x 21 + (58 : ℤ) * x 25 + (166 : ℤ) * x 26 + (282 : ℤ) * x 27 + (398 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_173 x h
  have r3 := rank_098 x h
  have r4 := rank_157 x h
  linear_combination 2 * r0 + 25 * r1 + 9 * r2 + 14 * r3 + 8 * r4

theorem cut4_42 (x : Coord) (h : Valid x) : (478005 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-12 : ℤ) * x 11 + (17 : ℤ) * x 18 + (-27 : ℤ) * x 21 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_142 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_177 x h
  have r5 := rank_178 x h
  linear_combination 19 * r0 + 5 * r1 + 13 * r2 + 3 * r3 + 7 * r4 + 5 * r5

theorem cut4_43 (x : Coord) (h : Valid x) : (366859 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 18 + (-19 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_185 x h
  have r4 := rank_113 x h
  have r5 := rank_148 x h
  linear_combination 1 * r0 + 14 * r1 + 10 * r2 + 9 * r3 + 3 * r4 + 4 * r5

theorem cut4_44 (x : Coord) (h : Valid x) : (1958885 : ℤ) ≤ (-1535 : ℤ) * x 0 + (-1077 : ℤ) * x 1 + (-619 : ℤ) * x 2 + (-206 : ℤ) * x 3 + (62 : ℤ) * x 4 + (63 : ℤ) * x 7 + (-45 : ℤ) * x 11 + (-80 : ℤ) * x 21 + (206 : ℤ) * x 25 + (619 : ℤ) * x 26 + (1077 : ℤ) * x 27 + (1535 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_146 x h
  have r5 := rank_148 x h
  have r6 := newrank_009 x h
  linear_combination 17 * r0 + 67 * r1 + 53 * r2 + 24 * r3 + 17 * r4 + 6 * r5 + 45 * r6

theorem cut4_45 (x : Coord) (h : Valid x) : (477900 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (-5 : ℤ) * x 4 + (27 : ℤ) * x 7 + (-12 : ℤ) * x 11 + (17 : ℤ) * x 18 + (-27 : ℤ) * x 21 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_144 x h
  have r4 := rank_177 x h
  linear_combination 19 * r0 + 13 * r1 + 3 * r2 + 5 * r3 + 12 * r4

theorem cut4_46 (x : Coord) (h : Valid x) : (487253 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (-5 : ℤ) * x 4 + (27 : ℤ) * x 7 + (-12 : ℤ) * x 11 + (-27 : ℤ) * x 21 + (17 : ℤ) * x 24 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_148 x h
  have r4 := newrank_009 x h
  linear_combination 19 * r0 + 13 * r1 + 3 * r2 + 5 * r3 + 12 * r4

theorem cut4_47 (x : Coord) (h : Valid x) : (87849 : ℤ) ≤ (-93 : ℤ) * x 0 + (-59 : ℤ) * x 1 + (-25 : ℤ) * x 2 + (9 : ℤ) * x 3 + (26 : ℤ) * x 4 + (-9 : ℤ) * x 7 + (-1 : ℤ) * x 11 + (3 : ℤ) * x 18 + (5 : ℤ) * x 21 + (-26 : ℤ) * x 24 + (-7 : ℤ) * x 25 + (25 : ℤ) * x 26 + (59 : ℤ) * x 27 + (93 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_142 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_177 x h
  have r5 := newrank_001 x h
  have r6 := newrank_003 x h
  linear_combination 3 * r0 + 2 * r1 + 2 * r2 + 5 * r3 + 1 * r4 + 2 * r5 + 2 * r6

theorem cut4_48 (x : Coord) (h : Valid x) : (266460 : ℤ) ≤ (-281 : ℤ) * x 0 + (-179 : ℤ) * x 1 + (-77 : ℤ) * x 2 + (25 : ℤ) * x 3 + (76 : ℤ) * x 4 + (13 : ℤ) * x 5 + (-36 : ℤ) * x 7 + (-3 : ℤ) * x 11 + (9 : ℤ) * x 18 + (17 : ℤ) * x 21 + (-76 : ℤ) * x 24 + (-25 : ℤ) * x 25 + (77 : ℤ) * x 26 + (179 : ℤ) * x 27 + (281 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_142 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_177 x h
  have r5 := newrank_001 x h
  linear_combination 6 * r0 + 6 * r1 + 8 * r2 + 15 * r3 + 3 * r4 + 13 * r5

theorem cut4_49 (x : Coord) (h : Valid x) : (139822 : ℤ) ≤ (-143 : ℤ) * x 0 + (-91 : ℤ) * x 1 + (-39 : ℤ) * x 2 + (13 : ℤ) * x 3 + (39 : ℤ) * x 4 + (-13 : ℤ) * x 5 + (-5 : ℤ) * x 7 + (-2 : ℤ) * x 11 + (5 : ℤ) * x 18 + (2 : ℤ) * x 21 + (-39 : ℤ) * x 24 + (39 : ℤ) * x 26 + (91 : ℤ) * x 27 + (143 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_142 x h
  have r2 := rank_113 x h
  have r3 := rank_177 x h
  have r4 := newrank_002 x h
  have r5 := newrank_003 x h
  linear_combination 1 * r0 + 3 * r1 + 7 * r2 + 2 * r3 + 10 * r4 + 3 * r5

theorem cut4_50 (x : Coord) (h : Valid x) : (106072 : ℤ) ≤ (-78 : ℤ) * x 0 + (-56 : ℤ) * x 1 + (-34 : ℤ) * x 2 + (-12 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-9 : ℤ) * x 5 + (10 : ℤ) * x 7 + (-3 : ℤ) * x 11 + (4 : ℤ) * x 18 + (-11 : ℤ) * x 21 + (9 : ℤ) * x 23 + (1 : ℤ) * x 24 + (12 : ℤ) * x 25 + (34 : ℤ) * x 26 + (56 : ℤ) * x 27 + (78 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_094 x h
  have r2 := rank_136 x h
  have r3 := rank_142 x h
  have r4 := rank_177 x h
  linear_combination 1 * r0 + 1 * r1 + 5 * r2 + 1 * r3 + 3 * r4

theorem cut4_51 (x : Coord) (h : Valid x) : (97128 : ℤ) ≤ (-98 : ℤ) * x 0 + (-64 : ℤ) * x 1 + (-30 : ℤ) * x 2 + (4 : ℤ) * x 3 + (21 : ℤ) * x 4 + (13 : ℤ) * x 5 + (-12 : ℤ) * x 7 + (-1 : ℤ) * x 11 + (3 : ℤ) * x 18 + (10 : ℤ) * x 21 + (-15 : ℤ) * x 23 + (-21 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (30 : ℤ) * x 26 + (64 : ℤ) * x 27 + (98 : ℤ) * x 28 := by
  have r0 := rank_142 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_177 x h
  have r4 := newrank_003 x h
  linear_combination 2 * r0 + 7 * r1 + 5 * r2 + 1 * r3 + 2 * r4

theorem cut4_52 (x : Coord) (h : Valid x) : (106131 : ℤ) ≤ (-78 : ℤ) * x 0 + (-56 : ℤ) * x 1 + (-34 : ℤ) * x 2 + (-12 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-9 : ℤ) * x 5 + (10 : ℤ) * x 7 + (-3 : ℤ) * x 11 + (4 : ℤ) * x 18 + (-11 : ℤ) * x 21 + (8 : ℤ) * x 23 + (1 : ℤ) * x 24 + (13 : ℤ) * x 25 + (34 : ℤ) * x 26 + (56 : ℤ) * x 27 + (78 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_142 x h
  have r3 := rank_177 x h
  have r4 := newrank_003 x h
  linear_combination 1 * r0 + 5 * r1 + 1 * r2 + 3 * r3 + 1 * r4

theorem cut4_53 (x : Coord) (h : Valid x) : (482160 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (-5 : ℤ) * x 4 + (27 : ℤ) * x 7 + (12 : ℤ) * x 10 + (-12 : ℤ) * x 11 + (5 : ℤ) * x 18 + (-27 : ℤ) * x 21 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_190 x h
  have r3 := rank_113 x h
  have r4 := rank_144 x h
  linear_combination 19 * r0 + 13 * r1 + 12 * r2 + 3 * r3 + 5 * r4

theorem cut4_54 (x : Coord) (h : Valid x) : (477120 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-5 : ℤ) * x 10 + (-12 : ℤ) * x 11 + (17 : ℤ) * x 18 + (-27 : ℤ) * x 21 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_142 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_177 x h
  linear_combination 19 * r0 + 5 * r1 + 13 * r2 + 3 * r3 + 12 * r4

theorem cut4_55 (x : Coord) (h : Valid x) : (484308 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (-5 : ℤ) * x 4 + (27 : ℤ) * x 7 + (-12 : ℤ) * x 11 + (12 : ℤ) * x 17 + (5 : ℤ) * x 18 + (-27 : ℤ) * x 21 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_192 x h
  have r4 := rank_144 x h
  linear_combination 19 * r0 + 13 * r1 + 3 * r2 + 12 * r3 + 5 * r4

theorem cut4_56 (x : Coord) (h : Valid x) : (83664 : ℤ) ≤ (-63 : ℤ) * x 0 + (-45 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (3 : ℤ) * x 7 + (3 : ℤ) * x 10 + (-1 : ℤ) * x 11 + (-2 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-3 : ℤ) * x 21 + (11 : ℤ) * x 25 + (27 : ℤ) * x 26 + (45 : ℤ) * x 27 + (63 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_102 x h
  have r3 := rank_190 x h
  have r4 := rank_144 x h
  have r5 := newrank_004 x h
  linear_combination 3 * r0 + 1 * r1 + 1 * r2 + 2 * r3 + 1 * r4 + 1 * r5

theorem cut4_57 (x : Coord) (h : Valid x) : (72849 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (2 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (38 : ℤ) * x 27 + (53 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_165 x h
  have r4 := rank_167 x h
  linear_combination 1 * r0 + 2 * r1 + 2 * r2 + 2 * r3 + 1 * r4

theorem cut4_58 (x : Coord) (h : Valid x) : (1523130 : ℤ) ≤ (-1158 : ℤ) * x 0 + (-812 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-86 : ℤ) * x 9 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_171 x h
  have r3 := rank_097 x h
  have r4 := rank_157 x h
  have r5 := rank_113 x h
  linear_combination 5 * r0 + 66 * r1 + 33 * r2 + 42 * r3 + 20 * r4 + 7 * r5

theorem cut4_59 (x : Coord) (h : Valid x) : (72675 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (1 : ℤ) * x 19 + (2 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (37 : ℤ) * x 27 + (53 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_165 x h
  linear_combination 1 * r0 + 2 * r1 + 2 * r2 + 3 * r3

end LeapsInBounds.Proofs.Golomb586Case4Direct
