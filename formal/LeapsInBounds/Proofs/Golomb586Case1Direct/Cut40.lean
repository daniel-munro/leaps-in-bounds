/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_800 (x : Coord) (h : Valid x) : (58617874482 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1610306 : ℤ) * x 17 + (-1449275 : ℤ) * x 18 + (-1449276 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_801 (x : Coord) (h : Valid x) : (58617874541 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1610306 : ℤ) * x 17 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_802 (x : Coord) (h : Valid x) : (58754750476 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-1449277 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-1449273 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_009 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_803 (x : Coord) (h : Valid x) : (58754750492 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-1449273 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_804 (x : Coord) (h : Valid x) : (58754750534 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-3059583 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1610306 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_104 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_805 (x : Coord) (h : Valid x) : (58754750551 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-3059584 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1610306 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_104 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_806 (x : Coord) (h : Valid x) : (58893236792 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-3059583 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-1449273 : ℤ) * x 21 + (1610303 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_106 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_009 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_807 (x : Coord) (h : Valid x) : (58893236808 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-3059584 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-1449273 : ℤ) * x 21 + (1610303 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_106 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_808 (x : Coord) (h : Valid x) : (58754750534 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1449277 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-1610306 : ℤ) * x 22 + (9017692 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_108 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_809 (x : Coord) (h : Valid x) : (58754750551 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-1610306 : ℤ) * x 22 + (9017692 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_108 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_810 (x : Coord) (h : Valid x) : (58291304284 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 18 + (-644122 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_157 x h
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

theorem cut_811 (x : Coord) (h : Valid x) : (58310144953 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (-1610308 : ℤ) * x 18 + (-644120 : ℤ) * x 19 + (-644122 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_157 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_096 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_812 (x : Coord) (h : Valid x) : (58426570011 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1610306 : ℤ) * x 17 + (-1449276 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_157 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_813 (x : Coord) (h : Valid x) : (58426570030 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1610306 : ℤ) * x 17 + (-1449277 : ℤ) * x 18 + (-644120 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_157 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_814 (x : Coord) (h : Valid x) : (58584380054 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 18 + (-644122 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_157 x h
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

theorem cut_815 (x : Coord) (h : Valid x) : (58593719894 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (-1449277 : ℤ) * x 18 + (-644120 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_816 (x : Coord) (h : Valid x) : (58719645800 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1610306 : ℤ) * x 17 + (-1449277 : ℤ) * x 18 + (-644120 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_817 (x : Coord) (h : Valid x) : (58856521810 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-1449277 : ℤ) * x 18 + (-644120 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_818 (x : Coord) (h : Valid x) : (58856521834 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1 : ℤ) * x 10 + (1610307 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (-1449277 : ℤ) * x 18 + (-644120 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_035 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_819 (x : Coord) (h : Valid x) : (58686795494 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1449277 : ℤ) * x 18 + (-644120 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (8051508 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_185 x h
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

end LeapsInBounds.Proofs.Golomb586Case1Direct
