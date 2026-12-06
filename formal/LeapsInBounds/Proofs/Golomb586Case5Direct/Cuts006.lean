/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0120 (x : Coord) (h : Valid x) : (125186 : ℤ) ≤ (-101 : ℤ) * x 0 + (-71 : ℤ) * x 1 + (-41 : ℤ) * x 2 + (-15 : ℤ) * x 3 + (14 : ℤ) * x 6 + (1 : ℤ) * x 7 + (-1 : ℤ) * x 21 + (15 : ℤ) * x 25 + (41 : ℤ) * x 26 + (64 : ℤ) * x 27 + (94 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0238 x h
  have r2 := rank_136 x h
  have r3 := rank_158 x h
  have r4 := rank_173 x h
  linear_combination 1 * r0 + 7 * r1 + 2 * r2 + 4 * r3 + 1 * r4

theorem cut5_0121 (x : Coord) (h : Valid x) : (159580 : ℤ) ≤ (-128 : ℤ) * x 0 + (-90 : ℤ) * x 1 + (-53 : ℤ) * x 2 + (-15 : ℤ) * x 3 + (18 : ℤ) * x 6 + (-7 : ℤ) * x 7 + (7 : ℤ) * x 21 + (15 : ℤ) * x 25 + (53 : ℤ) * x 26 + (83 : ℤ) * x 27 + (117 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank_148 x h
  have r4 := rank5_0796 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 7 * r1 + 4 * r2 + 4 * r3 + 1 * r4 + 2 * r5

theorem cut5_0122 (x : Coord) (h : Valid x) : (125186 : ℤ) ≤ (-94 : ℤ) * x 0 + (-64 : ℤ) * x 1 + (-41 : ℤ) * x 2 + (-15 : ℤ) * x 3 + (1 : ℤ) * x 7 + (-1 : ℤ) * x 21 + (-14 : ℤ) * x 22 + (15 : ℤ) * x 25 + (41 : ℤ) * x 26 + (71 : ℤ) * x 27 + (101 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0266 x h
  have r2 := rank_136 x h
  have r3 := rank_158 x h
  have r4 := rank_173 x h
  linear_combination 1 * r0 + 7 * r1 + 2 * r2 + 4 * r3 + 1 * r4

theorem cut5_0123 (x : Coord) (h : Valid x) : (360630 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 21 + (9 : ℤ) * x 22 + (37 : ℤ) * x 25 + (116 : ℤ) * x 26 + (184 : ℤ) * x 27 + (266 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0232 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0124 (x : Coord) (h : Valid x) : (364312 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-19 : ℤ) * x 21 + (9 : ℤ) * x 22 + (37 : ℤ) * x 25 + (116 : ℤ) * x 26 + (198 : ℤ) * x 27 + (280 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0232 x h
  have r3 := rank_136 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0125 (x : Coord) (h : Valid x) : (359128 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (23 : ℤ) * x 21 + (6 : ℤ) * x 22 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (184 : ℤ) * x 27 + (266 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0238 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0126 (x : Coord) (h : Valid x) : (360948 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 21 + (6 : ℤ) * x 22 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (184 : ℤ) * x 27 + (266 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0238 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0127 (x : Coord) (h : Valid x) : (367143 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-12 : ℤ) * x 19 + (-19 : ℤ) * x 21 + (45 : ℤ) * x 25 + (123 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_139 x h
  have r5 := rank5_0761 x h
  have r6 := rank_173 x h
  have r7 := rank_185 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 10 * r3 + 4 * r4 + 4 * r5 + 5 * r6 + 4 * r7

theorem cut5_0128 (x : Coord) (h : Valid x) : (359849 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (4 : ℤ) * x 4 + (19 : ℤ) * x 7 + (23 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_146 x h
  have r5 := rank_173 x h
  have r6 := rank_174 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 5 * r5 + 4 * r6

theorem cut5_0129 (x : Coord) (h : Valid x) : (356632 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 12 + (23 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (260 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank5_0822 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0130 (x : Coord) (h : Valid x) : (358198 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 19 + (23 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (260 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_167 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0131 (x : Coord) (h : Valid x) : (361357 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 10 + (23 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_174 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0132 (x : Coord) (h : Valid x) : (362950 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 17 + (23 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_176 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0133 (x : Coord) (h : Valid x) : (360405 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-4 : ℤ) * x 19 + (23 : ℤ) * x 21 + (41 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_157 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0134 (x : Coord) (h : Valid x) : (356895 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (27 : ℤ) * x 19 + (9 : ℤ) * x 21 + (37 : ℤ) * x 25 + (110 : ℤ) * x 26 + (178 : ℤ) * x 27 + (260 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank5_0760 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0135 (x : Coord) (h : Valid x) : (358452 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (18 : ℤ) * x 19 + (9 : ℤ) * x 21 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (178 : ℤ) * x 27 + (260 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_165 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0136 (x : Coord) (h : Valid x) : (358452 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 12 + (9 : ℤ) * x 21 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (260 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank5_0822 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0137 (x : Coord) (h : Valid x) : (363177 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 10 + (9 : ℤ) * x 21 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_174 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0138 (x : Coord) (h : Valid x) : (364770 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 17 + (9 : ℤ) * x 21 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_176 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0139 (x : Coord) (h : Valid x) : (364770 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 11 + (9 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_189 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5


end LeapsInBounds.Proofs.Golomb586Case5Direct
