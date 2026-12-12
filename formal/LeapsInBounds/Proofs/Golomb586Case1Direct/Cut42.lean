/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank03
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_840 (x : Coord) (h : Valid x) : (58739131073 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-7407390 : ℤ) * x 3 + (17 : ℤ) * x 4 + (-1449276 : ℤ) * x 7 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_841 (x : Coord) (h : Valid x) : (58739130879 : ℤ) ≤ (-43317254 : ℤ) * x 0 + (-30112730 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-7407388 : ℤ) * x 3 + (10 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_073 x h
  have r7 := rank_040 x h
  have r8 := rank_025 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_842 (x : Coord) (h : Valid x) : (58739130938 : ℤ) ≤ (-43317254 : ℤ) * x 0 + (-30112730 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-7407388 : ℤ) * x 3 + (10 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_843 (x : Coord) (h : Valid x) : (58739131021 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-7407388 : ℤ) * x 3 + (14 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_844 (x : Coord) (h : Valid x) : (58739131044 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-7407389 : ℤ) * x 3 + (15 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_845 (x : Coord) (h : Valid x) : (58739131068 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-7407389 : ℤ) * x 3 + (16 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_846 (x : Coord) (h : Valid x) : (58739131087 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-7407390 : ℤ) * x 3 + (17 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_847 (x : Coord) (h : Valid x) : (58739131104 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-7407391 : ℤ) * x 3 + (18 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_848 (x : Coord) (h : Valid x) : (58739131080 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-7407388 : ℤ) * x 3 + (14 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_849 (x : Coord) (h : Valid x) : (58739131104 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-7407389 : ℤ) * x 3 + (15 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_850 (x : Coord) (h : Valid x) : (58739131129 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-7407389 : ℤ) * x 3 + (16 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_851 (x : Coord) (h : Valid x) : (58739131149 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-7407390 : ℤ) * x 3 + (17 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_852 (x : Coord) (h : Valid x) : (58739131167 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-7407391 : ℤ) * x 3 + (18 : ℤ) * x 4 + (-1449278 : ℤ) * x 7 + (2 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_148 x h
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

theorem cut_853 (x : Coord) (h : Valid x) : (58840901729 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-8051508 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_149 x h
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

theorem cut_854 (x : Coord) (h : Valid x) : (58840901788 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-8051508 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (644122 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_149 x h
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

theorem cut_855 (x : Coord) (h : Valid x) : (58840902371 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-8051510 : ℤ) * x 3 + (14 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_149 x h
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

theorem cut_856 (x : Coord) (h : Valid x) : (58840902394 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-8051511 : ℤ) * x 3 + (15 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_149 x h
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

theorem cut_857 (x : Coord) (h : Valid x) : (58840902418 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-8051511 : ℤ) * x 3 + (16 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_149 x h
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

theorem cut_858 (x : Coord) (h : Valid x) : (58840902437 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162638 : ℤ) * x 2 + (-8051512 : ℤ) * x 3 + (17 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_149 x h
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

theorem cut_859 (x : Coord) (h : Valid x) : (58840902430 : ℤ) ≤ (-43317256 : ℤ) * x 0 + (-30112732 : ℤ) * x 1 + (-19162637 : ℤ) * x 2 + (-8051510 : ℤ) * x 3 + (14 : ℤ) * x 4 + (-1449280 : ℤ) * x 7 + (644126 : ℤ) * x 9 + (1449275 : ℤ) * x 10 + (-1449278 : ℤ) * x 18 + (3 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (7407386 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_149 x h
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

end LeapsInBounds.Proofs.Golomb586Case1Direct
