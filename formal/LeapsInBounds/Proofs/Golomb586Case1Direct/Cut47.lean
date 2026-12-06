/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_940 (x : Coord) (h : Valid x) : (59098872726 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449276 : ℤ) * x 10 + (-1449274 : ℤ) * x 11 + (1449275 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_191 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_035 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_941 (x : Coord) (h : Valid x) : (59098873146 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (1449275 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-13 : ℤ) * x 24 + (8051511 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_191 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_942 (x : Coord) (h : Valid x) : (59098873218 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (1449275 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-15 : ℤ) * x 24 + (8051511 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_191 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_943 (x : Coord) (h : Valid x) : (58718196463 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-3059582 : ℤ) * x 17 + (-1449276 : ℤ) * x 18 + (2 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (1449275 : ℤ) * x 24 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_195 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_037 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_944 (x : Coord) (h : Valid x) : (58718196480 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-3059582 : ℤ) * x 17 + (-1449277 : ℤ) * x 18 + (3 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (1449275 : ℤ) * x 24 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_195 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_037 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_945 (x : Coord) (h : Valid x) : (58840902052 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 17 + (-1449276 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449266 : ℤ) * x 24 + (8051511 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_195 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_080 x h
  have r7 := rank_076 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_946 (x : Coord) (h : Valid x) : (59098873146 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449262 : ℤ) * x 24 + (8051511 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_196 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_947 (x : Coord) (h : Valid x) : (59235588039 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1449275 : ℤ) * x 10 + (161031 : ℤ) * x 11 + (-3059582 : ℤ) * x 17 + (1 : ℤ) * x 18 + (805153 : ℤ) * x 21 + (1449262 : ℤ) * x 24 + (7407389 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (43317254 : ℤ) * x 28 := by
  have r0 := rank_197 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_064 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_948 (x : Coord) (h : Valid x) : (59235588083 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1449275 : ℤ) * x 10 + (161031 : ℤ) * x 11 + (-3059582 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (2 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (1449262 : ℤ) * x 24 + (7407389 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (43317254 : ℤ) * x 28 := by
  have r0 := rank_197 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_067 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_949 (x : Coord) (h : Valid x) : (59235588100 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1449275 : ℤ) * x 10 + (161031 : ℤ) * x 11 + (-3059582 : ℤ) * x 17 + (-2 : ℤ) * x 18 + (3 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (1449262 : ℤ) * x 24 + (7407389 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (43317254 : ℤ) * x 28 := by
  have r0 := rank_197 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_067 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_950 (x : Coord) (h : Valid x) : (59235588039 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 10 + (161031 : ℤ) * x 11 + (-1610307 : ℤ) * x 17 + (1 : ℤ) * x 18 + (805153 : ℤ) * x 21 + (1449262 : ℤ) * x 24 + (7407389 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (43317254 : ℤ) * x 28 := by
  have r0 := rank_198 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_064 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

end LeapsInBounds.Proofs.Golomb586Case1Direct
