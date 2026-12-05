/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank03
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_200 (x : Coord) (h : Valid x) : (57872786733 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_032 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_201 (x : Coord) (h : Valid x) : (57872786750 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_032 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_202 (x : Coord) (h : Valid x) : (57872786758 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644138 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_033 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_203 (x : Coord) (h : Valid x) : (57872786775 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958114 : ℤ) * x 3 + (644138 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_033 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_204 (x : Coord) (h : Valid x) : (57872786778 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958115 : ℤ) * x 3 + (644139 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_033 x h
  have r9 := rank_022 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_205 (x : Coord) (h : Valid x) : (57872786795 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958115 : ℤ) * x 3 + (644139 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_033 x h
  have r9 := rank_022 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_206 (x : Coord) (h : Valid x) : (57872786813 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-5958116 : ℤ) * x 3 + (644140 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_033 x h
  have r9 := rank_022 x h
  have r10 := rank_016 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_207 (x : Coord) (h : Valid x) : (57872786816 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162639 : ℤ) * x 2 + (-5958116 : ℤ) * x 3 + (644141 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_041 x h
  have r8 := rank_033 x h
  have r9 := rank_023 x h
  have r10 := rank_014 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_208 (x : Coord) (h : Valid x) : (58008052295 : ℤ) ≤ (-43317254 : ℤ) * x 0 + (-30112730 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644132 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-644123 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_040 x h
  have r8 := rank_035 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_209 (x : Coord) (h : Valid x) : (57973913253 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_147 x h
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

theorem cut_210 (x : Coord) (h : Valid x) : (57973913295 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_147 x h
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

theorem cut_211 (x : Coord) (h : Valid x) : (57973913312 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_147 x h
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

theorem cut_212 (x : Coord) (h : Valid x) : (57973913323 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (644124 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_147 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_072 x h
  have r7 := rank_038 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_213 (x : Coord) (h : Valid x) : (57973913365 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (644124 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_147 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_072 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_214 (x : Coord) (h : Valid x) : (57973913382 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (644122 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (644124 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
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

theorem cut_215 (x : Coord) (h : Valid x) : (57973913895 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-6602235 : ℤ) * x 3 + (644136 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_147 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_216 (x : Coord) (h : Valid x) : (57973913918 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-6602236 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_147 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_026 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_217 (x : Coord) (h : Valid x) : (57973913942 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-6602236 : ℤ) * x 3 + (644138 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_147 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_027 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_218 (x : Coord) (h : Valid x) : (57973913961 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-6602237 : ℤ) * x 3 + (644139 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_147 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_027 x h
  have r9 := rank_019 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_219 (x : Coord) (h : Valid x) : (57973913961 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-6602236 : ℤ) * x 3 + (644137 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (-644122 : ℤ) * x 10 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_147 x h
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

end LeapsInBounds.Proofs.Golomb586Case1Direct
