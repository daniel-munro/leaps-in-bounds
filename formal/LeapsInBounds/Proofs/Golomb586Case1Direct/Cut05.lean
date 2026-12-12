/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank00
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank02
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_100 (x : Coord) (h : Valid x) : (57866666839 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-20138862 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (-694444 : ℤ) * x 11 + (1388891 : ℤ) * x 17 + (-2 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_193 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_055 x h
  have r8 := rank_043 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_101 (x : Coord) (h : Valid x) : (57866666899 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-20138862 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (-694444 : ℤ) * x 11 + (1388891 : ℤ) * x 17 + (-2 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (2 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_193 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_058 x h
  have r8 := rank_043 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_102 (x : Coord) (h : Valid x) : (57866668942 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-20138862 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (-694444 : ℤ) * x 11 + (1388889 : ℤ) * x 17 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (-57 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750075 : ℤ) * x 28 := by
  have r0 := rank_193 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_085 x h
  have r7 := rank_074 x h
  have r8 := rank_005 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_103 (x : Coord) (h : Valid x) : (57975001381 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-20138862 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (-694444 : ℤ) * x 11 + (1388891 : ℤ) * x 17 + (-694446 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694408 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_193 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_080 x h
  have r7 := rank_055 x h
  have r8 := rank_005 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_104 (x : Coord) (h : Valid x) : (58033333388 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-20138862 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 17 + (-694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694446 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749972 : ℤ) * x 26 + (31250014 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_193 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_098 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_005 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_105 (x : Coord) (h : Valid x) : (58033337030 : ℤ) ≤ (-41666742 : ℤ) * x 0 + (-29166702 : ℤ) * x 1 + (-20138884 : ℤ) * x 2 + (-7638844 : ℤ) * x 3 + (61 : ℤ) * x 4 + (-2777778 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 17 + (-694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694408 : ℤ) * x 24 + (7638845 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750053 : ℤ) * x 28 := by
  have r0 := rank_193 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_098 x h
  have r6 := rank_081 x h
  have r7 := rank_057 x h
  have r8 := rank_003 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8

theorem cut_106 (x : Coord) (h : Valid x) : (57794446716 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249956 : ℤ) * x 3 + (-1388889 : ℤ) * x 4 + (-2777778 : ℤ) * x 7 + (-1388888 : ℤ) * x 10 + (1388888 : ℤ) * x 11 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-1388888 : ℤ) * x 21 + (-61 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250035 : ℤ) * x 27 + (43750077 : ℤ) * x 28 := by
  have r0 := rank_194 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_085 x h
  have r7 := rank_082 x h
  have r8 := rank_006 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_107 (x : Coord) (h : Valid x) : (57631946498 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249956 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (-1388888 : ℤ) * x 17 + (-694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (694445 : ℤ) * x 21 + (2083278 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (41666742 : ℤ) * x 28 := by
  have r0 := rank_198 x h
  have r1 := rank_146 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_085 x h
  have r7 := rank_056 x h
  have r8 := rank_005 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_108 (x : Coord) (h : Valid x) : (57631946514 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249956 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (-1388888 : ℤ) * x 17 + (-694445 : ℤ) * x 18 + (694445 : ℤ) * x 21 + (2083278 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (41666742 : ℤ) * x 28 := by
  have r0 := rank_198 x h
  have r1 := rank_146 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_085 x h
  have r7 := rank_056 x h
  have r8 := rank_008 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_109 (x : Coord) (h : Valid x) : (57572786163 : ℤ) ≤ (-43317252 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-6602233 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (2093397 : ℤ) * x 9 + (-1449275 : ℤ) * x 16 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_163 x h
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

theorem cut_110 (x : Coord) (h : Valid x) : (57348954157 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1610307 : ℤ) * x 17 + (644120 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (805156 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (-644137 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (30917886 : ℤ) * x 27 + (41867981 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_144 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_062 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_111 (x : Coord) (h : Valid x) : (57177939117 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_092 x h
  have r6 := rank_069 x h
  have r7 := rank_038 x h
  have r8 := rank_031 x h
  have r9 := rank_021 x h
  have r10 := rank_015 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_112 (x : Coord) (h : Valid x) : (57313204785 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (2898551 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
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

theorem cut_113 (x : Coord) (h : Valid x) : (57313204804 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-2 : ℤ) * x 18 + (2898552 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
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

theorem cut_114 (x : Coord) (h : Valid x) : (57313204821 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-805153 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (41867977 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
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

theorem cut_115 (x : Coord) (h : Valid x) : (57450081311 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1610307 : ℤ) * x 17 + (-2 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (805156 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (-15 : ℤ) * x 24 + (5958114 : ℤ) * x 25 + (19162637 : ℤ) * x 26 + (30917886 : ℤ) * x 27 + (41867981 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_101 x h
  have r5 := rank_092 x h
  have r6 := rank_085 x h
  have r7 := rank_084 x h
  have r8 := rank_062 x h
  have r9 := rank_018 x h
  have r10 := rank_010 x h
  linear_combination 1449275 * r0 + 644122 * r1 + 2254429 * r2 + 483092 * r3 + 1610306 * r4 + 161031 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_116 (x : Coord) (h : Valid x) : (57471014828 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059579 : ℤ) * x 21 + (-3 : ℤ) * x 22 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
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

theorem cut_117 (x : Coord) (h : Valid x) : (57471014870 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (-2 : ℤ) * x 18 + (2898552 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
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

theorem cut_118 (x : Coord) (h : Valid x) : (57471014887 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-1449276 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (-3 : ℤ) * x 18 + (2898553 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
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

theorem cut_119 (x : Coord) (h : Valid x) : (57606280555 : ℤ) ≤ (-41867977 : ℤ) * x 0 + (-30112728 : ℤ) * x 1 + (-19162633 : ℤ) * x 2 + (-5958111 : ℤ) * x 3 + (-3059582 : ℤ) * x 7 + (-1449275 : ℤ) * x 9 + (1610306 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (2898551 : ℤ) * x 19 + (-3059582 : ℤ) * x 21 + (5958111 : ℤ) * x 25 + (19162633 : ℤ) * x 26 + (30917882 : ℤ) * x 27 + (44122406 : ℤ) * x 28 := by
  have r0 := rank_164 x h
  have r1 := rank_148 x h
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

end LeapsInBounds.Proofs.Golomb586Case1Direct
