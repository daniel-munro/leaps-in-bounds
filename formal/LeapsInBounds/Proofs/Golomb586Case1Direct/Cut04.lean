/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank00
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_080 (x : Coord) (h : Valid x) : (57556946818 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (-57 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750075 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_097 x h
  have r6 := rank_085 x h
  have r7 := rank_075 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_081 (x : Coord) (h : Valid x) : (57556946952 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (-61 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250035 : ℤ) * x 27 + (43750077 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_097 x h
  have r6 := rank_085 x h
  have r7 := rank_083 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_082 (x : Coord) (h : Valid x) : (57616666896 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_083 (x : Coord) (h : Valid x) : (57616666914 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-2777776 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_084 (x : Coord) (h : Valid x) : (57616666958 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (2 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_085 (x : Coord) (h : Valid x) : (57616666976 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-2777778 : ℤ) * x 21 + (2 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_086 (x : Coord) (h : Valid x) : (57616668876 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (-55 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750075 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_085 x h
  have r7 := rank_056 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_087 (x : Coord) (h : Valid x) : (57616668938 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (-57 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750075 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_085 x h
  have r7 := rank_074 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_088 (x : Coord) (h : Valid x) : (57616666958 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_109 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_089 (x : Coord) (h : Valid x) : (57616666976 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (694444 : ℤ) * x 18 + (-2777778 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_109 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_090 (x : Coord) (h : Valid x) : (57665278631 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (694427 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250014 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_097 x h
  have r6 := rank_077 x h
  have r7 := rank_059 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_091 (x : Coord) (h : Valid x) : (57665279315 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (694408 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_097 x h
  have r6 := rank_080 x h
  have r7 := rank_059 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_092 (x : Coord) (h : Valid x) : (57665280082 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (694387 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750075 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_097 x h
  have r6 := rank_085 x h
  have r7 := rank_075 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_093 (x : Coord) (h : Valid x) : (57665277904 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-1388890 : ℤ) * x 7 + (-1388888 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694443 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694446 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749972 : ℤ) * x 26 + (31250014 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_103 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_094 (x : Coord) (h : Valid x) : (57725000088 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694443 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694446 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749972 : ℤ) * x 26 + (31250014 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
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

theorem cut_095 (x : Coord) (h : Valid x) : (57725000753 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694443 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694427 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250014 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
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

theorem cut_096 (x : Coord) (h : Valid x) : (57725001437 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694443 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777776 : ℤ) * x 21 + (694408 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_146 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_080 x h
  have r7 := rank_056 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_097 (x : Coord) (h : Valid x) : (57654166845 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-20138862 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (1388891 : ℤ) * x 17 + (-2 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-694443 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_193 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_098 x h
  have r6 := rank_069 x h
  have r7 := rank_055 x h
  have r8 := rank_043 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_098 (x : Coord) (h : Valid x) : (57654166862 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-20138862 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (1388891 : ℤ) * x 17 + (-3 : ℤ) * x 18 + (-694443 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_193 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_098 x h
  have r6 := rank_069 x h
  have r7 := rank_055 x h
  have r8 := rank_047 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_099 (x : Coord) (h : Valid x) : (57806946822 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-20138862 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (1388889 : ℤ) * x 10 + (-694444 : ℤ) * x 11 + (1388889 : ℤ) * x 17 + (694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (-57 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750075 : ℤ) * x 28 := by
  have r0 := rank_193 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_097 x h
  have r6 := rank_085 x h
  have r7 := rank_075 x h
  have r8 := rank_005 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

end LeapsInBounds.Proofs.Golomb586Case1Direct
