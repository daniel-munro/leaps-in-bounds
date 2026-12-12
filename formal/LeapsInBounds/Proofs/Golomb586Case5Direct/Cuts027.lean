/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0540 (x : Coord) (h : Valid x) : (1376351 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (35 : ℤ) * x 7 + (124 : ℤ) * x 21 + (56 : ℤ) * x 22 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (691 : ℤ) * x 27 + (999 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_106 x h
  have r3 := rank5_0238 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0541 (x : Coord) (h : Valid x) : (1369908 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (33 : ℤ) * x 7 + (36 : ℤ) * x 11 + (124 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_176 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0542 (x : Coord) (h : Valid x) : (1356287 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (-36 : ℤ) * x 17 + (73 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0543 (x : Coord) (h : Valid x) : (2645407 : ℤ) ≤ (-1969 : ℤ) * x 0 + (-1373 : ℤ) * x 1 + (-777 : ℤ) * x 2 + (-262 : ℤ) * x 3 + (-240 : ℤ) * x 7 + (-89 : ℤ) * x 18 + (159 : ℤ) * x 21 + (351 : ℤ) * x 25 + (858 : ℤ) * x 26 + (1373 : ℤ) * x 27 + (1969 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank5_0083 x h
  have r2 := rank5_0115 x h
  have r3 := rank_106 x h
  have r4 := rank5_0224 x h
  have r5 := rank_113 x h
  have r6 := rank5_0289 x h
  have r7 := rank_123 x h
  have r8 := rank_148 x h
  have r9 := rank_191 x h
  have r10 := rank5_1055 x h
  linear_combination 5 * r0 + 3 * r1 + 3 * r2 + 31 * r3 + 31 * r4 + 39 * r5 + 7 * r6 + 81 * r7 + 36 * r8 + 55 * r9 + 7 * r10

theorem cut5_0544 (x : Coord) (h : Valid x) : (1319774 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-90 : ℤ) * x 7 + (68 : ℤ) * x 19 + (90 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (668 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_118 x h
  have r4 := rank_148 x h
  have r5 := rank_165 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0545 (x : Coord) (h : Valid x) : (1326505 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-37 : ℤ) * x 7 + (68 : ℤ) * x 19 + (90 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (668 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_119 x h
  have r4 := rank_148 x h
  have r5 := rank_165 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0546 (x : Coord) (h : Valid x) : (1327407 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (16 : ℤ) * x 7 + (102 : ℤ) * x 19 + (90 : ℤ) * x 21 + (139 : ℤ) * x 25 + (360 : ℤ) * x 26 + (668 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_120 x h
  have r4 := rank_148 x h
  have r5 := rank5_0760 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0547 (x : Coord) (h : Valid x) : (1333289 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (16 : ℤ) * x 7 + (68 : ℤ) * x 19 + (90 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (668 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_120 x h
  have r4 := rank_148 x h
  have r5 := rank_165 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0548 (x : Coord) (h : Valid x) : (1340126 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (69 : ℤ) * x 7 + (68 : ℤ) * x 19 + (90 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (668 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_165 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0549 (x : Coord) (h : Valid x) : (1357976 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (69 : ℤ) * x 7 + (34 : ℤ) * x 10 + (90 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_174 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0550 (x : Coord) (h : Valid x) : (1363994 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (69 : ℤ) * x 7 + (34 : ℤ) * x 17 + (90 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_176 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0551 (x : Coord) (h : Valid x) : (1354362 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (69 : ℤ) * x 7 + (-15 : ℤ) * x 14 + (105 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank5_0677 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0552 (x : Coord) (h : Valid x) : (1320623 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-90 : ℤ) * x 7 + (102 : ℤ) * x 19 + (37 : ℤ) * x 21 + (139 : ℤ) * x 25 + (413 : ℤ) * x 26 + (668 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_123 x h
  have r4 := rank_148 x h
  have r5 := rank5_0760 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0553 (x : Coord) (h : Valid x) : (1326505 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-90 : ℤ) * x 7 + (68 : ℤ) * x 19 + (37 : ℤ) * x 21 + (139 : ℤ) * x 25 + (447 : ℤ) * x 26 + (668 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_123 x h
  have r4 := rank_148 x h
  have r5 := rank_165 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0554 (x : Coord) (h : Valid x) : (1350373 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-90 : ℤ) * x 7 + (-34 : ℤ) * x 11 + (37 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_123 x h
  have r4 := rank_148 x h
  have r5 := rank_189 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0555 (x : Coord) (h : Valid x) : (1327407 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-37 : ℤ) * x 7 + (102 : ℤ) * x 19 + (37 : ℤ) * x 21 + (139 : ℤ) * x 25 + (413 : ℤ) * x 26 + (668 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_124 x h
  have r4 := rank_148 x h
  have r5 := rank5_0760 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0556 (x : Coord) (h : Valid x) : (1341134 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (69 : ℤ) * x 7 + (102 : ℤ) * x 19 + (37 : ℤ) * x 21 + (139 : ℤ) * x 25 + (413 : ℤ) * x 26 + (668 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank5_0760 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0557 (x : Coord) (h : Valid x) : (1333289 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-90 : ℤ) * x 7 + (68 : ℤ) * x 19 + (-16 : ℤ) * x 21 + (139 : ℤ) * x 25 + (447 : ℤ) * x 26 + (721 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0458 x h
  have r4 := rank_148 x h
  have r5 := rank_165 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0558 (x : Coord) (h : Valid x) : (1357157 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-90 : ℤ) * x 7 + (-34 : ℤ) * x 11 + (-16 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0458 x h
  have r4 := rank_148 x h
  have r5 := rank_189 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0559 (x : Coord) (h : Valid x) : (1341325 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (58 : ℤ) * x 7 + (45 : ℤ) * x 12 + (90 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_115 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank5_0822 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5


end LeapsInBounds.Proofs.Golomb586Case5Direct
