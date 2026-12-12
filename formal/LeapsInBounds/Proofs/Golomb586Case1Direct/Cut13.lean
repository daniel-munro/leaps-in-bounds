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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_260 (x : Coord) (h : Valid x) : (58085025077 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-6602236 : ℤ) * x 3 + (16 : ℤ) * x 4 + (-1610311 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (161031 : ℤ) * x 10 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_149 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_073 x h
  have r7 := rank_042 x h
  have r8 := rank_033 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_261 (x : Coord) (h : Valid x) : (58210950256 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1449276 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_149 x h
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

theorem cut_262 (x : Coord) (h : Valid x) : (58210950275 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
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

theorem cut_263 (x : Coord) (h : Valid x) : (58210950292 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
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

theorem cut_264 (x : Coord) (h : Valid x) : (58968438413 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-2254429 : ℤ) * x 4 + (3059582 : ℤ) * x 7 + (2898551 : ℤ) * x 9 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_149 x h
  have r2 := rank_138 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_265 (x : Coord) (h : Valid x) : (58968438455 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-2254429 : ℤ) * x 4 + (3059582 : ℤ) * x 7 + (2898551 : ℤ) * x 9 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_149 x h
  have r2 := rank_138 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_266 (x : Coord) (h : Valid x) : (58968438472 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-2254429 : ℤ) * x 4 + (3059582 : ℤ) * x 7 + (2898551 : ℤ) * x 9 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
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

theorem cut_267 (x : Coord) (h : Valid x) : (58968438483 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-2254429 : ℤ) * x 4 + (3059580 : ℤ) * x 7 + (2898553 : ℤ) * x 9 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_149 x h
  have r2 := rank_138 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_072 x h
  have r7 := rank_038 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_268 (x : Coord) (h : Valid x) : (58968438525 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-2254429 : ℤ) * x 4 + (3059580 : ℤ) * x 7 + (2898553 : ℤ) * x 9 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_149 x h
  have r2 := rank_138 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_072 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_269 (x : Coord) (h : Valid x) : (58968438542 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-2254429 : ℤ) * x 4 + (3059580 : ℤ) * x 7 + (2898553 : ℤ) * x 9 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_167 x h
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

theorem cut_270 (x : Coord) (h : Valid x) : (58020289884 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3703704 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (644122 : ℤ) * x 14 + (-1 : ℤ) * x 18 + (1449276 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_151 x h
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

theorem cut_271 (x : Coord) (h : Valid x) : (58020289903 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3703704 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (644122 : ℤ) * x 14 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_151 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_272 (x : Coord) (h : Valid x) : (58020289920 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3703704 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (644122 : ℤ) * x 14 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_151 x h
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

theorem cut_273 (x : Coord) (h : Valid x) : (58157166638 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3703708 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (644122 : ℤ) * x 14 + (-1610309 : ℤ) * x 17 + (-2 : ℤ) * x 18 + (1449280 : ℤ) * x 19 + (805156 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (-15 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (41867981 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_151 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_088 x h
  have r7 := rank_086 x h
  have r8 := rank_062 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_274 (x : Coord) (h : Valid x) : (58020289884 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-644122 : ℤ) * x 14 + (-1 : ℤ) * x 18 + (1449276 : ℤ) * x 19 + (-161031 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_153 x h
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

theorem cut_275 (x : Coord) (h : Valid x) : (58020289903 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-644122 : ℤ) * x 14 + (-2 : ℤ) * x 18 + (1449277 : ℤ) * x 19 + (-161031 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_153 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_276 (x : Coord) (h : Valid x) : (58020289920 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-644122 : ℤ) * x 14 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-161031 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_153 x h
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

theorem cut_277 (x : Coord) (h : Valid x) : (58157166638 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-3059586 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-644122 : ℤ) * x 14 + (-1610309 : ℤ) * x 17 + (-2 : ℤ) * x 18 + (1449280 : ℤ) * x 19 + (1449278 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (-15 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (41867981 : ℤ) * x 28 := by
  have r0 := rank_167 x h
  have r1 := rank_153 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_088 x h
  have r7 := rank_086 x h
  have r8 := rank_062 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_278 (x : Coord) (h : Valid x) : (57968599667 : ℤ) ≤ (-43317254 : ℤ) * x 0 + (-30112730 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-5958113 : ℤ) * x 3 + (644132 : ℤ) * x 4 + (-3059584 : ℤ) * x 7 + (2 : ℤ) * x 9 + (-2093398 : ℤ) * x 10 + (1610307 : ℤ) * x 11 + (1449275 : ℤ) * x 17 + (-3 : ℤ) * x 18 + (1449278 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_168 x h
  have r1 := rank_146 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_040 x h
  have r8 := rank_035 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_279 (x : Coord) (h : Valid x) : (57934460608 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (1449275 : ℤ) * x 18 + (1449275 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_169 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

end LeapsInBounds.Proofs.Golomb586Case1Direct
