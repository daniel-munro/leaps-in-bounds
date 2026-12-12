/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_520 (x : Coord) (h : Valid x) : (59222061561 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (3059582 : ℤ) * x 7 + (-1 : ℤ) * x 18 + (-2898550 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (2254429 : ℤ) * x 24 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_157 x h
  have r2 := rank_139 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_521 (x : Coord) (h : Valid x) : (58273913009 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_522 (x : Coord) (h : Valid x) : (58431723018 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_025 x h
  have r9 := rank_017 x h
  have r10 := rank_009 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_523 (x : Coord) (h : Valid x) : (58431723075 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_524 (x : Coord) (h : Valid x) : (58431723094 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-2 : ℤ) * x 18 + (-644120 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_525 (x : Coord) (h : Valid x) : (58431723279 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-6 : ℤ) * x 24 + (6602235 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_077 x h
  have r7 := rank_076 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_526 (x : Coord) (h : Valid x) : (58431723375 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-9 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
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

theorem cut_527 (x : Coord) (h : Valid x) : (58431723461 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (-13 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_061 x h
  have r9 := rank_017 x h
  have r10 := rank_009 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_528 (x : Coord) (h : Valid x) : (58431723495 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-644122 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-13 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_063 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_529 (x : Coord) (h : Valid x) : (58431723519 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-13 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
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

theorem cut_530 (x : Coord) (h : Valid x) : (58431723533 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (-15 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_061 x h
  have r9 := rank_017 x h
  have r10 := rank_009 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_531 (x : Coord) (h : Valid x) : (58431723567 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-644122 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-15 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_063 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_532 (x : Coord) (h : Valid x) : (58431723591 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-15 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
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

theorem cut_533 (x : Coord) (h : Valid x) : (58431723610 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-16 : ℤ) * x 24 + (6602237 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_053 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_534 (x : Coord) (h : Valid x) : (58566988779 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_535 (x : Coord) (h : Valid x) : (58566988798 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-2 : ℤ) * x 18 + (-644120 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_536 (x : Coord) (h : Valid x) : (58566988915 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-4 : ℤ) * x 24 + (6602235 : ℤ) * x 25 + (19162635 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_077 x h
  have r7 := rank_068 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_537 (x : Coord) (h : Valid x) : (58566988983 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-6 : ℤ) * x 24 + (6602235 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_077 x h
  have r7 := rank_076 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_538 (x : Coord) (h : Valid x) : (58566989079 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-9 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_080 x h
  have r7 := rank_076 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_539 (x : Coord) (h : Valid x) : (58566989223 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-13 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_158 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

end LeapsInBounds.Proofs.Golomb586Case1Direct
