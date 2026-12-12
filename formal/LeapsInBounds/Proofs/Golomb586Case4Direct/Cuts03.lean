/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case4Direct.Cuts02
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case4Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

theorem cut4_60 (x : Coord) (h : Valid x) : (73197 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-2 : ℤ) * x 19 + (2 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (40 : ℤ) * x 27 + (53 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_167 x h
  linear_combination 1 * r0 + 2 * r1 + 2 * r2 + 3 * r3

theorem cut4_61 (x : Coord) (h : Valid x) : (325541 : ℤ) ≤ (-255 : ℤ) * x 0 + (-181 : ℤ) * x 1 + (-107 : ℤ) * x 2 + (-33 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-9 : ℤ) * x 9 + (1 : ℤ) * x 18 + (21 : ℤ) * x 19 + (-28 : ℤ) * x 21 + (33 : ℤ) * x 25 + (107 : ℤ) * x 26 + (175 : ℤ) * x 27 + (249 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_136 x h
  have r2 := rank_142 x h
  have r3 := rank_097 x h
  have r4 := rank_148 x h
  have r5 := rank_165 x h
  linear_combination 1 * r0 + 16 * r1 + 1 * r2 + 9 * r3 + 4 * r4 + 6 * r5

theorem cut4_62 (x : Coord) (h : Valid x) : (73722 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (2 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (40 : ℤ) * x 27 + (56 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_173 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  linear_combination 1 * r0 + 3 * r1 + 2 * r2 + 2 * r3

theorem cut4_63 (x : Coord) (h : Valid x) : (326585 : ℤ) ≤ (-255 : ℤ) * x 0 + (-181 : ℤ) * x 1 + (-107 : ℤ) * x 2 + (-33 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-9 : ℤ) * x 9 + (1 : ℤ) * x 18 + (15 : ℤ) * x 19 + (-28 : ℤ) * x 21 + (33 : ℤ) * x 25 + (107 : ℤ) * x 26 + (181 : ℤ) * x 27 + (249 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_136 x h
  have r2 := rank_142 x h
  have r3 := rank_097 x h
  have r4 := rank_148 x h
  have r5 := rank_167 x h
  linear_combination 1 * r0 + 16 * r1 + 1 * r2 + 9 * r3 + 4 * r4 + 6 * r5

theorem cut4_64 (x : Coord) (h : Valid x) : (507809 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (24 : ℤ) * x 19 + (-44 : ℤ) * x 21 + (50 : ℤ) * x 25 + (166 : ℤ) * x 26 + (282 : ℤ) * x 27 + (389 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_148 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 25 * r1 + 14 * r2 + 8 * r3 + 9 * r4

theorem cut4_65 (x : Coord) (h : Valid x) : (507507 : ℤ) ≤ (-389 : ℤ) * x 0 + (-273 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-33 : ℤ) * x 9 + (7 : ℤ) * x 19 + (-44 : ℤ) * x 21 + (58 : ℤ) * x 25 + (166 : ℤ) * x 26 + (282 : ℤ) * x 27 + (398 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_171 x h
  have r3 := rank_097 x h
  have r4 := rank_157 x h
  linear_combination 2 * r0 + 25 * r1 + 9 * r2 + 14 * r3 + 8 * r4

theorem cut4_66 (x : Coord) (h : Valid x) : (72675 : ℤ) ≤ (-53 : ℤ) * x 0 + (-37 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (-1 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (2 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (40 : ℤ) * x 27 + (56 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_171 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  linear_combination 1 * r0 + 3 * r1 + 2 * r2 + 2 * r3

theorem cut4_67 (x : Coord) (h : Valid x) : (506243 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (33 : ℤ) * x 19 + (-44 : ℤ) * x 21 + (50 : ℤ) * x 25 + (166 : ℤ) * x 26 + (273 : ℤ) * x 27 + (389 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_148 x h
  have r4 := rank_165 x h
  linear_combination 2 * r0 + 25 * r1 + 14 * r2 + 8 * r3 + 9 * r4

theorem cut4_68 (x : Coord) (h : Valid x) : (73024 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (2 : ℤ) * x 21 + (9 : ℤ) * x 25 + (24 : ℤ) * x 26 + (38 : ℤ) * x 27 + (53 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_170 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_165 x h
  linear_combination 1 * r0 + 1 * r1 + 2 * r2 + 2 * r3 + 2 * r4

theorem cut4_69 (x : Coord) (h : Valid x) : (1540455 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-20 : ℤ) * x 9 + (-33 : ℤ) * x 18 + (-103 : ℤ) * x 21 + (206 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_157 x h
  have r4 := rank_185 x h
  have r5 := rank_113 x h
  linear_combination 5 * r0 + 66 * r1 + 42 * r2 + 20 * r3 + 33 * r4 + 7 * r5

theorem cut4_70 (x : Coord) (h : Valid x) : (74250 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-3 : ℤ) * x 18 + (-5 : ℤ) * x 19 + (2 : ℤ) * x 21 + (11 : ℤ) * x 25 + (24 : ℤ) * x 26 + (40 : ℤ) * x 27 + (56 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_097 x h
  have r2 := rank_185 x h
  have r3 := rank_113 x h
  linear_combination 1 * r0 + 2 * r1 + 3 * r2 + 2 * r3

theorem cut4_71 (x : Coord) (h : Valid x) : (511750 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (30 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (14 : ℤ) * x 11 + (-23 : ℤ) * x 18 + (24 : ℤ) * x 19 + (-44 : ℤ) * x 21 + (14 : ℤ) * x 22 + (59 : ℤ) * x 25 + (166 : ℤ) * x 26 + (282 : ℤ) * x 27 + (389 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_170 x h
  have r3 := rank_104 x h
  have r4 := rank_148 x h
  linear_combination 2 * r0 + 25 * r1 + 9 * r2 + 14 * r3 + 8 * r4

theorem cut4_72 (x : Coord) (h : Valid x) : (90780 : ℤ) ≤ (-70 : ℤ) * x 0 + (-50 : ℤ) * x 1 + (-30 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (8 : ℤ) * x 7 + (-5 : ℤ) * x 9 + (2 : ℤ) * x 11 + (1 : ℤ) * x 18 + (6 : ℤ) * x 19 + (-10 : ℤ) * x 21 + (-2 : ℤ) * x 22 + (11 : ℤ) * x 25 + (30 : ℤ) * x 26 + (50 : ℤ) * x 27 + (69 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_142 x h
  have r2 := rank_170 x h
  have r3 := rank_099 x h
  linear_combination 5 * r0 + 2 * r1 + 1 * r2 + 2 * r3

theorem cut4_73 (x : Coord) (h : Valid x) : (260408 : ℤ) ≤ (-209 : ℤ) * x 0 + (-147 : ℤ) * x 1 + (-85 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (9 : ℤ) * x 6 + (35 : ℤ) * x 7 + (-24 : ℤ) * x 9 + (24 : ℤ) * x 19 + (-35 : ℤ) * x 21 + (-9 : ℤ) * x 22 + (23 : ℤ) * x 25 + (85 : ℤ) * x 26 + (147 : ℤ) * x 27 + (209 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_148 x h
  linear_combination 2 * r0 + 16 * r1 + 5 * r2 + 8 * r3

theorem cut4_74 (x : Coord) (h : Valid x) : (27664 : ℤ) ≤ (-21 : ℤ) * x 0 + (-15 : ℤ) * x 1 + (-9 : ℤ) * x 2 + (-3 : ℤ) * x 3 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (4 : ℤ) * x 25 + (9 : ℤ) * x 26 + (15 : ℤ) * x 27 + (20 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_170 x h
  have r2 := rank_097 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2

theorem cut4_75 (x : Coord) (h : Valid x) : (510968 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (-9 : ℤ) * x 18 + (15 : ℤ) * x 19 + (-44 : ℤ) * x 21 + (59 : ℤ) * x 25 + (166 : ℤ) * x 26 + (282 : ℤ) * x 27 + (398 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_185 x h
  have r4 := rank_148 x h
  linear_combination 2 * r0 + 25 * r1 + 14 * r2 + 9 * r3 + 8 * r4

theorem cut4_76 (x : Coord) (h : Valid x) : (1394048 : ℤ) ≤ (-1070 : ℤ) * x 0 + (-762 : ℤ) * x 1 + (-454 : ℤ) * x 2 + (-146 : ℤ) * x 3 + (20 : ℤ) * x 7 + (45 : ℤ) * x 9 + (-45 : ℤ) * x 18 + (-20 : ℤ) * x 21 + (191 : ℤ) * x 25 + (454 : ℤ) * x 26 + (762 : ℤ) * x 27 + (1025 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_170 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank_148 x h
  linear_combination 2 * r0 + 37 * r1 + 45 * r2 + 38 * r3 + 24 * r4 + 8 * r5

theorem cut4_77 (x : Coord) (h : Valid x) : (509384 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (-9 : ℤ) * x 18 + (24 : ℤ) * x 19 + (-44 : ℤ) * x 21 + (59 : ℤ) * x 25 + (166 : ℤ) * x 26 + (282 : ℤ) * x 27 + (389 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_136 x h
  have r2 := rank_170 x h
  have r3 := rank_097 x h
  have r4 := rank_148 x h
  linear_combination 2 * r0 + 25 * r1 + 9 * r2 + 14 * r3 + 8 * r4

theorem cut4_78 (x : Coord) (h : Valid x) : (478895 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-12 : ℤ) * x 11 + (12 : ℤ) * x 18 + (-27 : ℤ) * x 21 + (57 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_142 x h
  have r2 := rank_097 x h
  have r3 := rank_190 x h
  have r4 := rank_113 x h
  have r5 := rank_177 x h
  linear_combination 19 * r0 + 5 * r1 + 13 * r2 + 5 * r3 + 3 * r4 + 7 * r5

theorem cut4_79 (x : Coord) (h : Valid x) : (370112 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (18 : ℤ) * x 7 + (10 : ℤ) * x 10 + (-9 : ℤ) * x 11 + (-19 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_136 x h
  have r2 := rank_097 x h
  have r3 := rank_190 x h
  have r4 := rank_113 x h
  have r5 := rank_148 x h
  linear_combination 1 * r0 + 14 * r1 + 10 * r2 + 9 * r3 + 3 * r4 + 4 * r5

end LeapsInBounds.Proofs.Golomb586Case4Direct
