/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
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

theorem cut5_0740 (x : Coord) (h : Valid x) : (1523669 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (83 : ℤ) * x 7 + (20 : ℤ) * x 14 + (29 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0703 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0741 (x : Coord) (h : Valid x) : (1523669 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-20 : ℤ) * x 14 + (49 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0712 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0742 (x : Coord) (h : Valid x) : (1529115 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-66 : ℤ) * x 15 + (95 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0451 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0743 (x : Coord) (h : Valid x) : (1537827 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-66 : ℤ) * x 20 + (-37 : ℤ) * x 21 + (239 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0466 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0744 (x : Coord) (h : Valid x) : (1500063 : ℤ) ≤ (-1092 : ℤ) * x 0 + (-746 : ℤ) * x 1 + (-466 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (-29 : ℤ) * x 7 + (-119 : ℤ) * x 9 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_157 x h
  have r5 := rank5_0863 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0745 (x : Coord) (h : Valid x) : (1526610 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (33 : ℤ) * x 12 + (-103 : ℤ) * x 21 + (153 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1178 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank5_0822 x h
  have r6 := rank5_0854 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 13 * r5 + 20 * r6

theorem cut5_0746 (x : Coord) (h : Valid x) : (1517421 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (119 : ℤ) * x 19 + (-103 : ℤ) * x 21 + (153 : ℤ) * x 25 + (466 : ℤ) * x 26 + (812 : ℤ) * x 27 + (1158 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank5_0760 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0747 (x : Coord) (h : Valid x) : (1523130 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (86 : ℤ) * x 19 + (-103 : ℤ) * x 21 + (153 : ℤ) * x 25 + (499 : ℤ) * x 26 + (812 : ℤ) * x 27 + (1158 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank_165 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0748 (x : Coord) (h : Valid x) : (1534647 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (20 : ℤ) * x 19 + (-103 : ℤ) * x 21 + (153 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0749 (x : Coord) (h : Valid x) : (1531147 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-20 : ℤ) * x 16 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_157 x h
  have r5 := rank5_0859 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 20 * r5 + 13 * r6

theorem cut5_0750 (x : Coord) (h : Valid x) : (1534647 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-20 : ℤ) * x 9 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_157 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0751 (x : Coord) (h : Valid x) : (1537827 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0752 (x : Coord) (h : Valid x) : (1543635 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-206 : ℤ) * x 3 + (103 : ℤ) * x 7 + (33 : ℤ) * x 10 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_174 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0753 (x : Coord) (h : Valid x) : (1549476 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-206 : ℤ) * x 3 + (103 : ℤ) * x 7 + (33 : ℤ) * x 17 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_176 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0754 (x : Coord) (h : Valid x) : (1543635 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-33 : ℤ) * x 18 + (-103 : ℤ) * x 21 + (206 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_185 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0755 (x : Coord) (h : Valid x) : (1549476 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-33 : ℤ) * x 11 + (-103 : ℤ) * x 21 + (206 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_189 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0756 (x : Coord) (h : Valid x) : (1535252 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (83 : ℤ) * x 7 + (53 : ℤ) * x 14 + (-136 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0703 x h
  have r5 := rank5_0846 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0757 (x : Coord) (h : Valid x) : (1541027 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (83 : ℤ) * x 7 + (20 : ℤ) * x 14 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0703 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0758 (x : Coord) (h : Valid x) : (1541027 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-20 : ℤ) * x 14 + (-83 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0712 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0759 (x : Coord) (h : Valid x) : (1546605 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-239 : ℤ) * x 3 + (103 : ℤ) * x 7 + (66 : ℤ) * x 8 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0484 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5


end LeapsInBounds.Proofs.Golomb586Case5Direct
