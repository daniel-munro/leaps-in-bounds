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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_180 (x : Coord) (h : Valid x) : (57857005166 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_166 x h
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

theorem cut_181 (x : Coord) (h : Valid x) : (57857005266 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1449276 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-4 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162635 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_166 x h
  have r1 := rank_148 x h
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

theorem cut_182 (x : Coord) (h : Valid x) : (57857005334 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1449276 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-6 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_166 x h
  have r1 := rank_148 x h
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

theorem cut_183 (x : Coord) (h : Valid x) : (57857005430 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1449276 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-9 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_166 x h
  have r1 := rank_148 x h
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

theorem cut_184 (x : Coord) (h : Valid x) : (57851852126 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610307 : ℤ) * x 17 + (644120 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (-644122 : ℤ) * x 24 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_144 x h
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

theorem cut_185 (x : Coord) (h : Valid x) : (57990338979 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610307 : ℤ) * x 17 + (-966186 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (1610306 : ℤ) * x 22 + (-644138 : ℤ) * x 24 + (5958115 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (41867981 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_144 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_106 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_067 x h
  have r9 := rank_054 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_186 (x : Coord) (h : Valid x) : (57990338979 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610307 : ℤ) * x 17 + (644120 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (-1610306 : ℤ) * x 22 + (-644138 : ℤ) * x 24 + (7568421 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (41867981 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_144 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_110 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_067 x h
  have r9 := rank_054 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_187 (x : Coord) (h : Valid x) : (57872786567 : ℤ) ≤ (-43317254 : ℤ) * x 0 + (-30112730 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (10 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (644120 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644122 : ℤ) * x 24 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_144 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_040 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_188 (x : Coord) (h : Valid x) : (57872786099 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_189 (x : Coord) (h : Valid x) : (57872786141 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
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

theorem cut_190 (x : Coord) (h : Valid x) : (57872786158 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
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

theorem cut_191 (x : Coord) (h : Valid x) : (57872786567 : ℤ) ≤ (-43317254 : ℤ) * x 0 + (-30112730 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644132 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_040 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_192 (x : Coord) (h : Valid x) : (57872786584 : ℤ) ≤ (-43317254 : ℤ) * x 0 + (-30112730 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644132 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_040 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_193 (x : Coord) (h : Valid x) : (57872786667 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644136 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_194 (x : Coord) (h : Valid x) : (57872786690 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_026 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_195 (x : Coord) (h : Valid x) : (57872786714 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644138 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_027 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_196 (x : Coord) (h : Valid x) : (57872786733 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958115 : ℤ) * x 3 + (644139 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_027 x h
  have r9 := rank_019 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_197 (x : Coord) (h : Valid x) : (57872786750 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958116 : ℤ) * x 3 + (644140 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_027 x h
  have r9 := rank_019 x h
  have r10 := rank_011 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_198 (x : Coord) (h : Valid x) : (57872786709 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644136 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_199 (x : Coord) (h : Valid x) : (57872786726 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644136 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

end LeapsInBounds.Proofs.Golomb586Case1Direct
