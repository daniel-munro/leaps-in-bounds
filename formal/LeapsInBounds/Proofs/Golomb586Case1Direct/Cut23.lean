/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_460 (x : Coord) (h : Valid x) : (58464573400 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-2 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_149 x h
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

theorem cut_461 (x : Coord) (h : Valid x) : (58464573417 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_149 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_462 (x : Coord) (h : Valid x) : (58464573517 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-4 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162635 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_149 x h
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

theorem cut_463 (x : Coord) (h : Valid x) : (58464573585 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-6 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_149 x h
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

theorem cut_464 (x : Coord) (h : Valid x) : (58464573681 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-9 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_149 x h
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

theorem cut_465 (x : Coord) (h : Valid x) : (58464573825 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-13 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_149 x h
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

theorem cut_466 (x : Coord) (h : Valid x) : (59222061597 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-2254429 : ℤ) * x 4 + (3059582 : ℤ) * x 7 + (2898551 : ℤ) * x 9 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_149 x h
  have r2 := rank_138 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_467 (x : Coord) (h : Valid x) : (59222061667 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-2254429 : ℤ) * x 4 + (3059580 : ℤ) * x 7 + (2898553 : ℤ) * x 9 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_149 x h
  have r2 := rank_138 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_072 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_468 (x : Coord) (h : Valid x) : (59222062246 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-2254429 : ℤ) * x 4 + (3059578 : ℤ) * x 7 + (2898555 : ℤ) * x 9 + (-2 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-15 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_149 x h
  have r2 := rank_138 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_087 x h
  have r7 := rank_086 x h
  have r8 := rank_065 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_469 (x : Coord) (h : Valid x) : (58227536378 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 18 + (-644122 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644122 : ℤ) * x 24 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_154 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_470 (x : Coord) (h : Valid x) : (58227536401 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644121 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644122 : ℤ) * x 24 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_154 x h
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

theorem cut_471 (x : Coord) (h : Valid x) : (58236876691 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (644122 : ℤ) * x 18 + (-644122 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644137 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_154 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_063 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_472 (x : Coord) (h : Valid x) : (58236876715 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (644121 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644137 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_154 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_473 (x : Coord) (h : Valid x) : (58236876734 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (644121 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644138 : ℤ) * x 24 + (6602237 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_154 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_053 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_474 (x : Coord) (h : Valid x) : (58362802621 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1610306 : ℤ) * x 17 + (644121 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (-644137 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_154 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_475 (x : Coord) (h : Valid x) : (58362802640 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1610306 : ℤ) * x 17 + (644121 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (-644138 : ℤ) * x 24 + (6602237 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_154 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_053 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_476 (x : Coord) (h : Valid x) : (58499678607 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (644122 : ℤ) * x 18 + (-644122 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (-644137 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_154 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_063 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_477 (x : Coord) (h : Valid x) : (58499678631 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (644121 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (-644137 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_154 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_478 (x : Coord) (h : Valid x) : (58499678650 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (644121 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (-644138 : ℤ) * x 24 + (6602237 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_154 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_053 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_479 (x : Coord) (h : Valid x) : (58329308135 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (644121 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (-644137 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_155 x h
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

end LeapsInBounds.Proofs.Golomb586Case1Direct
