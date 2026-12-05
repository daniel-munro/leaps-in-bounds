/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank00
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_040 (x : Coord) (h : Valid x) : (56920141301 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249956 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (2083333 : ℤ) * x 11 + (-694443 : ℤ) * x 17 + (-694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (694443 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (-61 : ℤ) * x 24 + (8333288 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250035 : ℤ) * x 27 + (41666744 : ℤ) * x 28 := by
  have r0 := rank_187 x h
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

theorem cut_041 (x : Coord) (h : Valid x) : (56967361349 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694445 : ℤ) * x 18 + (694443 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_102 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_042 (x : Coord) (h : Valid x) : (56968750175 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (694445 : ℤ) * x 11 + (-1388889 : ℤ) * x 18 + (694445 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_187 x h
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

theorem cut_043 (x : Coord) (h : Valid x) : (56968750204 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (694445 : ℤ) * x 11 + (-1388890 : ℤ) * x 18 + (1 : ℤ) * x 19 + (694445 : ℤ) * x 21 + (7638843 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666724 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_100 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_046 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_044 (x : Coord) (h : Valid x) : (57027777897 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-1388888 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (694445 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_187 x h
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

theorem cut_045 (x : Coord) (h : Valid x) : (57027777915 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-1388889 : ℤ) * x 18 + (694445 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_187 x h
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

theorem cut_046 (x : Coord) (h : Valid x) : (57027777977 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-1388889 : ℤ) * x 18 + (694443 : ℤ) * x 21 + (2 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_047 (x : Coord) (h : Valid x) : (57027777977 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694445 : ℤ) * x 18 + (694443 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_048 (x : Coord) (h : Valid x) : (57087500099 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694445 : ℤ) * x 18 + (694445 : ℤ) * x 21 + (-2083332 : ℤ) * x 22 + (9027732 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_110 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_049 (x : Coord) (h : Valid x) : (57238194621 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-1388890 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_102 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_050 (x : Coord) (h : Valid x) : (57238194639 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694445 : ℤ) * x 18 + (-1388890 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_102 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_051 (x : Coord) (h : Valid x) : (57238197404 : ℤ) ≤ (-41666742 : ℤ) * x 0 + (-29166700 : ℤ) * x 1 + (-18749994 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (57 : ℤ) * x 4 + (-2777797 : ℤ) * x 7 + (19 : ℤ) * x 9 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694445 : ℤ) * x 18 + (-1388890 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (7638846 : ℤ) * x 25 + (18749972 : ℤ) * x 26 + (31250014 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_102 x h
  have r5 := rank_101 x h
  have r6 := rank_073 x h
  have r7 := rank_060 x h
  have r8 := rank_049 x h
  have r9 := rank_001 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_052 (x : Coord) (h : Valid x) : (57298611267 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-1388889 : ℤ) * x 18 + (-1388890 : ℤ) * x 21 + (2 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_053 (x : Coord) (h : Valid x) : (57298611249 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-1388890 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_054 (x : Coord) (h : Valid x) : (57298611267 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694445 : ℤ) * x 18 + (-1388890 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_055 (x : Coord) (h : Valid x) : (57298611296 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694446 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1388890 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333287 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750057 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_046 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_056 (x : Coord) (h : Valid x) : (57358333451 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694445 : ℤ) * x 18 + (-1388890 : ℤ) * x 21 + (-2083330 : ℤ) * x 22 + (9027732 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_110 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_057 (x : Coord) (h : Valid x) : (57358333480 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-694446 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1388890 : ℤ) * x 21 + (-2083330 : ℤ) * x 22 + (9027731 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750057 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_111 x h
  have r5 := rank_110 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_046 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_058 (x : Coord) (h : Valid x) : (57456946399 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249956 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (694445 : ℤ) * x 11 + (-2083332 : ℤ) * x 18 + (-694445 : ℤ) * x 19 + (-1388888 : ℤ) * x 21 + (694389 : ℤ) * x 24 + (8333288 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750075 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_156 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_100 x h
  have r6 := rank_085 x h
  have r7 := rank_056 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_059 (x : Coord) (h : Valid x) : (57515974139 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249956 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (1388889 : ℤ) * x 11 + (-2083332 : ℤ) * x 18 + (-694445 : ℤ) * x 19 + (-1388888 : ℤ) * x 21 + (694389 : ℤ) * x 24 + (8333288 : ℤ) * x 25 + (18749991 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750075 : ℤ) * x 28 := by
  have r0 := rank_187 x h
  have r1 := rank_156 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_085 x h
  have r7 := rank_056 x h
  have r8 := rank_007 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

end LeapsInBounds.Proofs.Golomb586Case1Direct
