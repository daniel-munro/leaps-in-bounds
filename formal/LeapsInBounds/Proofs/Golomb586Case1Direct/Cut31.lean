/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_620 (x : Coord) (h : Valid x) : (58426570011 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (805153 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_177 x h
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

theorem cut_621 (x : Coord) (h : Valid x) : (58584380054 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (1449275 : ℤ) * x 18 + (-644122 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_177 x h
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

theorem cut_622 (x : Coord) (h : Valid x) : (58593720056 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (1449275 : ℤ) * x 18 + (-644122 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-6 : ℤ) * x 24 + (6602235 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_177 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_077 x h
  have r7 := rank_076 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_623 (x : Coord) (h : Valid x) : (58593720079 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-6 : ℤ) * x 24 + (6602235 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_177 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_077 x h
  have r7 := rank_076 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_624 (x : Coord) (h : Valid x) : (58593720175 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-9 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_177 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_080 x h
  have r7 := rank_076 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_625 (x : Coord) (h : Valid x) : (58593720319 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-13 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_177 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_626 (x : Coord) (h : Valid x) : (58719646225 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-1449276 : ℤ) * x 21 + (-13 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_177 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_079 x h
  have r8 := rank_065 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_627 (x : Coord) (h : Valid x) : (59477133938 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (1449275 : ℤ) * x 18 + (-2898551 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (2254429 : ℤ) * x 24 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_177 x h
  have r1 := rank_157 x h
  have r2 := rank_139 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_628 (x : Coord) (h : Valid x) : (59477133961 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (1449274 : ℤ) * x 18 + (-2898550 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (2254429 : ℤ) * x 24 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_177 x h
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

theorem cut_629 (x : Coord) (h : Valid x) : (58686795919 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1449275 : ℤ) * x 11 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-13 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_177 x h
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

theorem cut_630 (x : Coord) (h : Valid x) : (58686795991 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (-1449275 : ℤ) * x 11 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-15 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_177 x h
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

theorem cut_631 (x : Coord) (h : Valid x) : (58393719682 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-2093398 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (644122 : ℤ) * x 14 + (1449275 : ℤ) * x 18 + (-644122 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_177 x h
  have r1 := rank_159 x h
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

theorem cut_632 (x : Coord) (h : Valid x) : (58393719705 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-2093398 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (644122 : ℤ) * x 14 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_177 x h
  have r1 := rank_159 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_633 (x : Coord) (h : Valid x) : (58393719682 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-644122 : ℤ) * x 14 + (1449275 : ℤ) * x 18 + (-644122 : ℤ) * x 19 + (-161031 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_177 x h
  have r1 := rank_161 x h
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

theorem cut_634 (x : Coord) (h : Valid x) : (58393719705 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-644122 : ℤ) * x 14 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-161031 : ℤ) * x 21 + (6602233 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_177 x h
  have r1 := rank_161 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_635 (x : Coord) (h : Valid x) : (58638003622 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (1449275 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (2093396 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644131 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_178 x h
  have r1 := rank_144 x h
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

theorem cut_636 (x : Coord) (h : Valid x) : (58638003766 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (1449275 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (2093396 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644135 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571683 : ℤ) * x 28 := by
  have r0 := rank_178 x h
  have r1 := rank_144 x h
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

theorem cut_637 (x : Coord) (h : Valid x) : (58638003838 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (1449275 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (2093396 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644137 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_178 x h
  have r1 := rank_144 x h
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

theorem cut_638 (x : Coord) (h : Valid x) : (58638003857 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (1449275 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (2093395 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644137 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_178 x h
  have r1 := rank_144 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_639 (x : Coord) (h : Valid x) : (58638003877 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (1449275 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (2093395 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (-644138 : ℤ) * x 24 + (5958115 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367161 : ℤ) * x 27 + (45571685 : ℤ) * x 28 := by
  have r0 := rank_178 x h
  have r1 := rank_144 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_065 x h
  have r9 := rank_054 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

end LeapsInBounds.Proofs.Golomb586Case1Direct
