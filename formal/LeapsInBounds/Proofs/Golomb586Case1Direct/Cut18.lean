/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_360 (x : Coord) (h : Valid x) : (58537037759 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-966185 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1449274 : ℤ) * x 21 + (1610304 : ℤ) * x 22 + (-644137 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_144 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_106 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_017 x h
  have r10 := rank_009 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_361 (x : Coord) (h : Valid x) : (58398551516 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (644120 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-1610306 : ℤ) * x 22 + (-644138 : ℤ) * x 24 + (7568421 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_144 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_108 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_054 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_362 (x : Coord) (h : Valid x) : (58227536859 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (644121 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (-644137 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_145 x h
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

theorem cut_363 (x : Coord) (h : Valid x) : (58227536917 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (644121 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644137 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_145 x h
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

theorem cut_364 (x : Coord) (h : Valid x) : (58126409283 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_365 (x : Coord) (h : Valid x) : (58126409925 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644136 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_366 (x : Coord) (h : Valid x) : (58126409949 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_032 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_367 (x : Coord) (h : Valid x) : (58126409974 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644138 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_033 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_368 (x : Coord) (h : Valid x) : (58126409994 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958115 : ℤ) * x 3 + (644139 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_033 x h
  have r9 := rank_022 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_369 (x : Coord) (h : Valid x) : (58126410012 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958116 : ℤ) * x 3 + (644140 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_033 x h
  have r9 := rank_022 x h
  have r10 := rank_016 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_370 (x : Coord) (h : Valid x) : (58261675017 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-3059582 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-2 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_068 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_371 (x : Coord) (h : Valid x) : (58261675874 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644138 : ℤ) * x 4 + (-3059582 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-10 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_081 x h
  have r7 := rank_033 x h
  have r8 := rank_020 x h
  have r9 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 4 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_372 (x : Coord) (h : Valid x) : (58227536507 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (644124 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_147 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_072 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_373 (x : Coord) (h : Valid x) : (58227537103 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-6602236 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_147 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_032 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_374 (x : Coord) (h : Valid x) : (58227537128 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-6602236 : ℤ) * x 3 + (644138 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_147 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_033 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_375 (x : Coord) (h : Valid x) : (57447826019 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30837366 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-724638 : ℤ) * x 7 + (3703705 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_120 x h
  have r3 := rank_119 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_069 x h
  have r8 := rank_038 x h
  have r9 := rank_029 x h
  have r10 := rank_020 x h
  have r11 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 724638 * r2 + 1529791 * r3 + 483092 * r4 + 1610306 * r5 + 161031 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut_376 (x : Coord) (h : Valid x) : (57541304321 : ℤ) ≤ (-44041890 : ℤ) * x 0 + (-30837366 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (3703705 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_121 x h
  have r3 := rank_119 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_069 x h
  have r8 := rank_038 x h
  have r9 := rank_029 x h
  have r10 := rank_020 x h
  have r11 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 724638 * r2 + 1529791 * r3 + 483092 * r4 + 1610306 * r5 + 161031 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut_377 (x : Coord) (h : Valid x) : (57737117569 : ℤ) ≤ (-44041890 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (1529791 : ℤ) * x 7 + (3703705 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_121 x h
  have r3 := rank_120 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_069 x h
  have r8 := rank_038 x h
  have r9 := rank_029 x h
  have r10 := rank_020 x h
  have r11 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 724638 * r2 + 1529791 * r3 + 483092 * r4 + 1610306 * r5 + 161031 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut_378 (x : Coord) (h : Valid x) : (57831320509 : ℤ) ≤ (-44041890 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (1529791 : ℤ) * x 7 + (2979067 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (17632842 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_127 x h
  have r3 := rank_120 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_069 x h
  have r8 := rank_038 x h
  have r9 := rank_029 x h
  have r10 := rank_020 x h
  have r11 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 724638 * r2 + 1529791 * r3 + 483092 * r4 + 1610306 * r5 + 161031 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut_379 (x : Coord) (h : Valid x) : (58028663548 : ℤ) ≤ (-44041890 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (1529791 : ℤ) * x 7 + (1449276 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_127 x h
  have r3 := rank_126 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_069 x h
  have r8 := rank_038 x h
  have r9 := rank_029 x h
  have r10 := rank_020 x h
  have r11 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 724638 * r2 + 1529791 * r3 + 483092 * r4 + 1610306 * r5 + 161031 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11

end LeapsInBounds.Proofs.Golomb586Case1Direct
