/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case6Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false

theorem cut6_0 (x : Coord) (h : Valid x) : (561830 : ℤ) ≤ (-427 : ℤ) * x 0 + (-305 : ℤ) * x 1 + (-183 : ℤ) * x 2 + (-75 : ℤ) * x 3 + (27 : ℤ) * x 7 + (70 : ℤ) * x 25 + (183 : ℤ) * x 26 + (305 : ℤ) * x 27 + (405 : ℤ) * x 28 := by
  have r0 := rank_142 x h
  have r1 := rank_174 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_101 x h
  have r5 := rank_188 x h
  have r6 := rank_131 x h
  have r7 := rank_107 x h
  have r8 := rank_113 x h
  have r9 := rank_192 x h
  linear_combination 6 * r0 + 5 * r1 + 6 * r2 + 5 * r3 + 3 * r4 + 5 * r5 + 22 * r6 + 1 * r7 + 4 * r8 + 4 * r9

theorem cut6_1 (x : Coord) (h : Valid x) : (82964 : ℤ) ≤ (-60 : ℤ) * x 0 + (-42 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (11 : ℤ) * x 25 + (27 : ℤ) * x 26 + (45 : ℤ) * x 27 + (61 : ℤ) * x 28 := by
  have r0 := rank_142 x h
  have r1 := rank_101 x h
  have r2 := rank_128 x h
  have r3 := rank_133 x h
  have r4 := rank_107 x h
  have r5 := rank_113 x h
  have r6 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 2 * r2 + 1 * r3 + 1 * r4 + 1 * r5 + 2 * r6

theorem cut6_2 (x : Coord) (h : Valid x) : (82447 : ℤ) ≤ (-60 : ℤ) * x 0 + (-42 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (4 : ℤ) * x 21 + (11 : ℤ) * x 25 + (27 : ℤ) * x 26 + (42 : ℤ) * x 27 + (60 : ℤ) * x 28 := by
  have r0 := rank_142 x h
  have r1 := rank_101 x h
  have r2 := rank_124 x h
  have r3 := rank_107 x h
  have r4 := rank_113 x h
  have r5 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 3 * r2 + 1 * r3 + 1 * r4 + 2 * r5

theorem cut6_3 (x : Coord) (h : Valid x) : (83134 : ℤ) ≤ (-63 : ℤ) * x 0 + (-45 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (3 : ℤ) * x 7 + (-3 : ℤ) * x 21 + (10 : ℤ) * x 25 + (27 : ℤ) * x 26 + (45 : ℤ) * x 27 + (63 : ℤ) * x 28 := by
  have r0 := rank_136 x h
  have r1 := rank_142 x h
  have r2 := rank_173 x h
  have r3 := rank_097 x h
  have r4 := rank_107 x h
  have r5 := rank_113 x h
  have r6 := rank_192 x h
  linear_combination 3 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 1 * r4 + 1 * r5 + 1 * r6

theorem cut6_4 (x : Coord) (h : Valid x) : (82834 : ℤ) ≤ (-60 : ℤ) * x 0 + (-42 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (1 : ℤ) * x 21 + (11 : ℤ) * x 25 + (27 : ℤ) * x 26 + (45 : ℤ) * x 27 + (60 : ℤ) * x 28 := by
  have r0 := rank_142 x h
  have r1 := rank_101 x h
  have r2 := rank_128 x h
  have r3 := rank_107 x h
  have r4 := rank_113 x h
  have r5 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 3 * r2 + 1 * r3 + 1 * r4 + 2 * r5

end LeapsInBounds.Proofs.Golomb586Case6Direct
