/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_120 (x : Coord) (h : Valid x) : (57606280574 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-2 : ℤ) * x 18 + (2898552 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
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

theorem cut_121 (x : Coord) (h : Valid x) : (57606280591 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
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

theorem cut_122 (x : Coord) (h : Valid x) : (57462802242 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-3059582 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (1610306 : ℤ) * x 11 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_123 (x : Coord) (h : Valid x) : (57462802668 : ℤ) ≤ (-43317254 : ℤ) * x 0 + (-30112730 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644132 : ℤ) * x 4 + (-3059584 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (1610306 : ℤ) * x 11 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_040 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_124 (x : Coord) (h : Valid x) : (57462802908 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-3059586 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (1610306 : ℤ) * x 11 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_032 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_125 (x : Coord) (h : Valid x) : (57599678702 : ℤ) ≤ (-43317254 : ℤ) * x 0 + (-30112730 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644132 : ℤ) * x 4 + (-3059584 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644123 : ℤ) * x 10 + (1610307 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_040 x h
  have r8 := rank_035 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_126 (x : Coord) (h : Valid x) : (57620612291 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (2898552 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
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

theorem cut_127 (x : Coord) (h : Valid x) : (57620612308 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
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

theorem cut_128 (x : Coord) (h : Valid x) : (57620612512 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644128 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_070 x h
  have r7 := rank_040 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_129 (x : Coord) (h : Valid x) : (57620612658 : ℤ) ≤ (-43317254 : ℤ) * x 0 + (-30112730 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644132 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_071 x h
  have r7 := rank_040 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_130 (x : Coord) (h : Valid x) : (57620612800 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644136 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_071 x h
  have r7 := rank_041 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_131 (x : Coord) (h : Valid x) : (57620612824 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_071 x h
  have r7 := rank_041 x h
  have r8 := rank_032 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_132 (x : Coord) (h : Valid x) : (57620612869 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958115 : ℤ) * x 3 + (644139 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_071 x h
  have r7 := rank_041 x h
  have r8 := rank_033 x h
  have r9 := rank_022 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_133 (x : Coord) (h : Valid x) : (57620612933 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644136 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (2898552 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_134 (x : Coord) (h : Valid x) : (57620612950 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644136 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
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

theorem cut_135 (x : Coord) (h : Valid x) : (57620612957 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (2898552 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_032 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_136 (x : Coord) (h : Valid x) : (57620612974 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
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

theorem cut_137 (x : Coord) (h : Valid x) : (57755878579 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-1 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_071 x h
  have r7 := rank_041 x h
  have r8 := rank_036 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_138 (x : Coord) (h : Valid x) : (57563929420 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1610306 : ℤ) * x 17 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_034 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_139 (x : Coord) (h : Valid x) : (57563929420 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_165 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_035 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

end LeapsInBounds.Proofs.Golomb586Case1Direct
