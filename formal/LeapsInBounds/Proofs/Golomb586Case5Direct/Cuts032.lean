/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0640 (x : Coord) (h : Valid x) : (2669899 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (-89 : ℤ) * x 7 + (35 : ℤ) * x 14 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank5_0703 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0641 (x : Coord) (h : Valid x) : (2683117 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-35 : ℤ) * x 16 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_157 x h
  have r6 := rank5_0859 x h
  have r7 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 35 * r6 + 23 * r7

theorem cut5_0642 (x : Coord) (h : Valid x) : (2689242 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-35 : ℤ) * x 9 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_157 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0643 (x : Coord) (h : Valid x) : (2705015 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-58 : ℤ) * x 18 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_185 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0644 (x : Coord) (h : Valid x) : (2715281 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-58 : ℤ) * x 11 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0645 (x : Coord) (h : Valid x) : (2700407 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (143 : ℤ) * x 7 + (35 : ℤ) * x 14 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank5_0703 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0646 (x : Coord) (h : Valid x) : (2710235 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (62 : ℤ) * x 7 + (116 : ℤ) * x 13 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0488 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0647 (x : Coord) (h : Valid x) : (2710235 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-116 : ℤ) * x 20 + (-183 : ℤ) * x 21 + (424 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0527 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0648 (x : Coord) (h : Valid x) : (2666781 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-54 : ℤ) * x 7 + (-105 : ℤ) * x 16 + (-171 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0476 x h
  have r5 := rank_133 x h
  have r6 := rank_157 x h
  have r7 := rank5_0914 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 58 * r4 + 58 * r5 + 35 * r6 + 35 * r7 + 23 * r8

theorem cut5_0649 (x : Coord) (h : Valid x) : (2676795 : ℤ) ≤ (-2051 : ℤ) * x 0 + (-1445 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (108 : ℤ) * x 7 + (-35 : ℤ) * x 14 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank5_0481 x h
  have r5 := rank_136 x h
  have r6 := rank_157 x h
  have r7 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 35 * r4 + 81 * r5 + 35 * r6 + 58 * r7

theorem cut5_0650 (x : Coord) (h : Valid x) : (2672681 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1418 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_133 x h
  have r5 := rank_135 x h
  have r6 := rank_158 x h
  have r7 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 62 * r4 + 54 * r5 + 35 * r6 + 58 * r7

theorem cut5_0651 (x : Coord) (h : Valid x) : (2689675 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-35 : ℤ) * x 10 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank_156 x h
  have r7 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 81 * r4 + 35 * r5 + 35 * r6 + 58 * r7

theorem cut5_0652 (x : Coord) (h : Valid x) : (2684425 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-35 : ℤ) * x 16 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_157 x h
  have r6 := rank5_0859 x h
  have r7 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 35 * r6 + 23 * r7

theorem cut5_0653 (x : Coord) (h : Valid x) : (2690550 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-35 : ℤ) * x 9 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_157 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0654 (x : Coord) (h : Valid x) : (2706323 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-58 : ℤ) * x 18 + (-195 : ℤ) * x 21 + (378 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_185 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0655 (x : Coord) (h : Valid x) : (2716589 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-58 : ℤ) * x 11 + (-195 : ℤ) * x 21 + (378 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0656 (x : Coord) (h : Valid x) : (2701715 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (143 : ℤ) * x 7 + (35 : ℤ) * x 14 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank5_0703 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0657 (x : Coord) (h : Valid x) : (2711543 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (62 : ℤ) * x 7 + (116 : ℤ) * x 13 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank5_0488 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0658 (x : Coord) (h : Valid x) : (2711543 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-116 : ℤ) * x 20 + (-195 : ℤ) * x 21 + (436 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank5_0527 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0659 (x : Coord) (h : Valid x) : (2697435 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (166 : ℤ) * x 7 + (12 : ℤ) * x 12 + (-195 : ℤ) * x 21 + (320 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0349 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
