/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank04
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_760 (x : Coord) (h : Valid x) : (58739130631 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449273 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449271 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162635 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_077 x h
  have r7 := rank_068 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_761 (x : Coord) (h : Valid x) : (58739130680 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449269 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
  have r1 := rank_148 x h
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

theorem cut_762 (x : Coord) (h : Valid x) : (58739130699 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449273 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449269 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_077 x h
  have r7 := rank_076 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_763 (x : Coord) (h : Valid x) : (58739130776 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449266 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
  have r1 := rank_148 x h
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

theorem cut_764 (x : Coord) (h : Valid x) : (58739130795 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449273 : ℤ) * x 18 + (2 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449266 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_080 x h
  have r7 := rank_076 x h
  have r8 := rank_065 x h
  have r9 := rank_021 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_765 (x : Coord) (h : Valid x) : (58874396246 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (161031 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449273 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
  have r1 := rank_148 x h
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

theorem cut_766 (x : Coord) (h : Valid x) : (58874396316 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (161031 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449271 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162635 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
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

theorem cut_767 (x : Coord) (h : Valid x) : (58874396384 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (161031 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449269 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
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

theorem cut_768 (x : Coord) (h : Valid x) : (58840901933 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449275 : ℤ) * x 18 + (-644122 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449269 : ℤ) * x 24 + (6602235 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
  have r1 := rank_157 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_077 x h
  have r7 := rank_076 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_769 (x : Coord) (h : Valid x) : (58840901956 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449269 : ℤ) * x 24 + (6602235 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
  have r1 := rank_157 x h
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

theorem cut_770 (x : Coord) (h : Valid x) : (58840902052 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (-644121 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449266 : ℤ) * x 24 + (6602236 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_183 x h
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

theorem cut_771 (x : Coord) (h : Valid x) : (58905314370 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (1610306 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (2093396 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (805144 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367159 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_184 x h
  have r1 := rank_144 x h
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

theorem cut_772 (x : Coord) (h : Valid x) : (59006441290 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (1610306 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449273 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_184 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_069 x h
  have r7 := rank_068 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_773 (x : Coord) (h : Valid x) : (59006441360 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (1610306 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449271 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162635 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_184 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_077 x h
  have r7 := rank_068 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_774 (x : Coord) (h : Valid x) : (59006441428 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (1610306 : ℤ) * x 10 + (-1449275 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449269 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_184 x h
  have r1 := rank_148 x h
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

theorem cut_775 (x : Coord) (h : Valid x) : (59141706994 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-3220613 : ℤ) * x 7 + (1610306 : ℤ) * x 10 + (161031 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449273 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_184 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_094 x h
  have r6 := rank_069 x h
  have r7 := rank_068 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_776 (x : Coord) (h : Valid x) : (59141707064 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-3220613 : ℤ) * x 7 + (1610306 : ℤ) * x 10 + (161031 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449271 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162635 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_184 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_094 x h
  have r6 := rank_077 x h
  have r7 := rank_068 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_777 (x : Coord) (h : Valid x) : (59141707132 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-7407386 : ℤ) * x 3 + (-3220613 : ℤ) * x 7 + (1610306 : ℤ) * x 10 + (161031 : ℤ) * x 11 + (-1449275 : ℤ) * x 17 + (1449274 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (1449269 : ℤ) * x 24 + (5958113 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_184 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_094 x h
  have r6 := rank_077 x h
  have r7 := rank_076 x h
  have r8 := rank_031 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_778 (x : Coord) (h : Valid x) : (57610144755 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-16908204 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3703705 : ℤ) * x 7 + (-1449275 : ℤ) * x 18 + (1449276 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_123 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_779 (x : Coord) (h : Valid x) : (57628985382 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-16908204 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3864736 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (-1610306 : ℤ) * x 18 + (1610307 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_148 x h
  have r2 := rank_123 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_096 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

end LeapsInBounds.Proofs.Golomb586Case1Direct
