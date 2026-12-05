/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank00
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_020 (x : Coord) (h : Valid x) : (56747916804 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1388888 : ℤ) * x 11 + (-1388889 : ℤ) * x 17 + (694444 : ℤ) * x 18 + (-1388890 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (6249955 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_102 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_048 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_021 (x : Coord) (h : Valid x) : (56808333415 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1388888 : ℤ) * x 11 + (-1388889 : ℤ) * x 17 + (694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-1388890 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (6944399 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_044 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_022 (x : Coord) (h : Valid x) : (56808333432 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1388888 : ℤ) * x 11 + (-1388889 : ℤ) * x 17 + (694444 : ℤ) * x 18 + (-1388890 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (6944399 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_048 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_023 (x : Coord) (h : Valid x) : (56968750157 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (-694444 : ℤ) * x 11 + (1388890 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (694445 : ℤ) * x 21 + (6249955 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_180 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_100 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_024 (x : Coord) (h : Valid x) : (56968750175 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (-694444 : ℤ) * x 11 + (1388889 : ℤ) * x 18 + (694445 : ℤ) * x 21 + (6249955 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_180 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_100 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_025 (x : Coord) (h : Valid x) : (57027777897 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388890 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (694445 : ℤ) * x 21 + (6249955 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_180 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_026 (x : Coord) (h : Valid x) : (57027777915 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 18 + (694445 : ℤ) * x 21 + (6249955 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_180 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_027 (x : Coord) (h : Valid x) : (57298612464 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249956 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388890 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-1388888 : ℤ) * x 21 + (-36 : ℤ) * x 24 + (6249955 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_180 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_080 x h
  have r7 := rank_056 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_028 (x : Coord) (h : Valid x) : (57298613167 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249956 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388890 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-1388888 : ℤ) * x 21 + (-55 : ℤ) * x 24 + (6249955 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750075 : ℤ) * x 28 := by
  have r0 := rank_180 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_085 x h
  have r7 := rank_056 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_029 (x : Coord) (h : Valid x) : (57476388957 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (694446 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694446 : ℤ) * x 24 + (6249955 : ℤ) * x 25 + (18749972 : ℤ) * x 26 + (31250014 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_181 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_030 (x : Coord) (h : Valid x) : (57476389622 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (694446 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694427 : ℤ) * x 24 + (6249955 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250014 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_181 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_077 x h
  have r7 := rank_056 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_031 (x : Coord) (h : Valid x) : (57534722253 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388888 : ℤ) * x 17 + (694446 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694446 : ℤ) * x 24 + (6249955 : ℤ) * x 25 + (18749972 : ℤ) * x 26 + (31250014 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_181 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_098 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_032 (x : Coord) (h : Valid x) : (57643749945 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-694444 : ℤ) * x 4 + (-2777778 : ℤ) * x 7 + (694444 : ℤ) * x 10 + (1388889 : ℤ) * x 17 + (694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694446 : ℤ) * x 24 + (6249955 : ℤ) * x 25 + (18749972 : ℤ) * x 26 + (31250014 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_181 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_098 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_005 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_033 (x : Coord) (h : Valid x) : (57643753587 : ℤ) ≤ (-41666742 : ℤ) * x 0 + (-29166702 : ℤ) * x 1 + (-18749995 : ℤ) * x 2 + (-7638844 : ℤ) * x 3 + (-694383 : ℤ) * x 4 + (-2777778 : ℤ) * x 7 + (694444 : ℤ) * x 10 + (1388889 : ℤ) * x 17 + (694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694408 : ℤ) * x 24 + (6249956 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750053 : ℤ) * x 28 := by
  have r0 := rank_181 x h
  have r1 := rank_148 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_098 x h
  have r6 := rank_081 x h
  have r7 := rank_057 x h
  have r8 := rank_003 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8

theorem cut_034 (x : Coord) (h : Valid x) : (56781944606 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1388888 : ℤ) * x 11 + (-1388889 : ℤ) * x 17 + (-694445 : ℤ) * x 18 + (694443 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_048 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_035 (x : Coord) (h : Valid x) : (57052777879 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1388888 : ℤ) * x 11 + (-1388889 : ℤ) * x 17 + (-694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-1388890 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_044 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_036 (x : Coord) (h : Valid x) : (57052777896 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1388888 : ℤ) * x 11 + (-1388889 : ℤ) * x 17 + (-694445 : ℤ) * x 18 + (-1388890 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_048 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_037 (x : Coord) (h : Valid x) : (56920141233 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (2083333 : ℤ) * x 11 + (-2083332 : ℤ) * x 17 + (-694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (694443 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (-59 : ℤ) * x 24 + (8333288 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250035 : ℤ) * x 27 + (41666742 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_141 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_085 x h
  have r7 := rank_078 x h
  have r8 := rank_005 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_038 (x : Coord) (h : Valid x) : (56920141301 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (2083333 : ℤ) * x 11 + (-2083332 : ℤ) * x 17 + (-694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (694443 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (-61 : ℤ) * x 24 + (8333288 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250035 : ℤ) * x 27 + (41666744 : ℤ) * x 28 := by
  have r0 := rank_186 x h
  have r1 := rank_141 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_085 x h
  have r7 := rank_083 x h
  have r8 := rank_005 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_039 (x : Coord) (h : Valid x) : (56920141233 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249956 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (2083333 : ℤ) * x 11 + (-694443 : ℤ) * x 17 + (-694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (694443 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (-59 : ℤ) * x 24 + (8333288 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250035 : ℤ) * x 27 + (41666742 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_141 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_085 x h
  have r7 := rank_078 x h
  have r8 := rank_005 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

end LeapsInBounds.Proofs.Golomb586Case1Direct
