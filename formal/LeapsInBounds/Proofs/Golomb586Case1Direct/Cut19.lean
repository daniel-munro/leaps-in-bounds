/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_380 (x : Coord) (h : Valid x) : (58123591126 : ℤ) ≤ (-44041890 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (1529791 : ℤ) * x 7 + (724638 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30837366 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_131 x h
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

theorem cut_381 (x : Coord) (h : Valid x) : (57730434839 : ℤ) ≤ (-44041890 : ℤ) * x 0 + (-30837366 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (2254429 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30837366 : ℤ) * x 27 + (44041890 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_132 x h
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

theorem cut_382 (x : Coord) (h : Valid x) : (58322463956 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30837366 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-724638 : ℤ) * x 7 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_135 x h
  have r3 := rank_133 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_069 x h
  have r8 := rank_038 x h
  have r9 := rank_029 x h
  have r10 := rank_020 x h
  have r11 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 724638 * r2 + 1529791 * r3 + 483092 * r4 + 1610306 * r5 + 161031 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut_383 (x : Coord) (h : Valid x) : (58219243342 : ℤ) ≤ (-44041890 : ℤ) * x 0 + (-30837366 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1529791 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44041890 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_136 x h
  have r3 := rank_128 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_069 x h
  have r8 := rank_038 x h
  have r9 := rank_029 x h
  have r10 := rank_020 x h
  have r11 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 724638 * r2 + 1529791 * r3 + 483092 * r4 + 1610306 * r5 + 161031 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut_384 (x : Coord) (h : Valid x) : (58418116172 : ℤ) ≤ (-44041890 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (1529791 : ℤ) * x 7 + (-1529791 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (44041890 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_136 x h
  have r3 := rank_130 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_069 x h
  have r8 := rank_038 x h
  have r9 := rank_029 x h
  have r10 := rank_020 x h
  have r11 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 724638 * r2 + 1529791 * r3 + 483092 * r4 + 1610306 * r5 + 161031 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut_385 (x : Coord) (h : Valid x) : (58418116172 : ℤ) ≤ (-44041890 : ℤ) * x 0 + (-30837366 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_136 x h
  have r3 := rank_133 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_069 x h
  have r8 := rank_038 x h
  have r9 := rank_029 x h
  have r10 := rank_020 x h
  have r11 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 724638 * r2 + 1529791 * r3 + 483092 * r4 + 1610306 * r5 + 161031 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut_386 (x : Coord) (h : Valid x) : (58618518793 : ℤ) ≤ (-44041890 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (1529791 : ℤ) * x 7 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (32367157 : ℤ) * x 27 + (45571681 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_136 x h
  have r3 := rank_135 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_069 x h
  have r8 := rank_038 x h
  have r9 := rank_029 x h
  have r10 := rank_020 x h
  have r11 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 724638 * r2 + 1529791 * r3 + 483092 * r4 + 1610306 * r5 + 161031 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut_387 (x : Coord) (h : Valid x) : (56784701818 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-16908204 : ℤ) * x 2 + (-3703682 : ℤ) * x 3 + (-5958134 : ℤ) * x 7 + (3703705 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_117 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_388 (x : Coord) (h : Valid x) : (57068759872 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-16908204 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3703705 : ℤ) * x 7 + (3703705 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_118 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_389 (x : Coord) (h : Valid x) : (57078099670 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-16908204 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3864736 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (3703705 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_118 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_094 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_390 (x : Coord) (h : Valid x) : (57364412153 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-161031 : ℤ) * x 18 + (3864736 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_119 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_095 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_391 (x : Coord) (h : Valid x) : (57373912982 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1610307 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (-161031 : ℤ) * x 18 + (3864736 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_119 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_096 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_392 (x : Coord) (h : Valid x) : (57490338059 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (3703705 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_119 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_393 (x : Coord) (h : Valid x) : (57490338059 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1610306 : ℤ) * x 17 + (5314011 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_119 x h
  have r3 := rank_113 x h
  have r4 := rank_100 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_394 (x : Coord) (h : Valid x) : (57627214069 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (5314011 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (16908204 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_119 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_395 (x : Coord) (h : Valid x) : (57490338059 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-16908204 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-5314011 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (1449276 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_123 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_396 (x : Coord) (h : Valid x) : (57499677857 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-16908204 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-5475042 : ℤ) * x 7 + (161031 : ℤ) * x 10 + (1610306 : ℤ) * x 11 + (1449276 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_123 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_094 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_397 (x : Coord) (h : Valid x) : (57778904971 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (1449276 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_124 x h
  have r3 := rank_113 x h
  have r4 := rank_098 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_398 (x : Coord) (h : Valid x) : (57915780981 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (1610306 : ℤ) * x 11 + (-1610306 : ℤ) * x 17 + (3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_124 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_029 x h
  have r9 := rank_020 x h
  have r10 := rank_013 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_399 (x : Coord) (h : Valid x) : (58227536378 : ℤ) ≤ (-45571681 : ℤ) * x 0 + (-32367157 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (3059582 : ℤ) * x 7 + (1449276 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30112728 : ℤ) * x 27 + (43317252 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_148 x h
  have r2 := rank_127 x h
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
