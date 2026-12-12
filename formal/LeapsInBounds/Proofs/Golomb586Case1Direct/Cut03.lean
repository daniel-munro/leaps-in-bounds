/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank00
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank10
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank09
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_060 (x : Coord) (h : Valid x) : (57037500371 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (694445 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694445 : ℤ) * x 18 + (-694445 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_188 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_061 (x : Coord) (h : Valid x) : (57095833649 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388889 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-694445 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_188 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_098 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_062 (x : Coord) (h : Valid x) : (57097222493 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (694445 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694445 : ℤ) * x 18 + (-694443 : ℤ) * x 21 + (-1388888 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_188 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_109 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_063 (x : Coord) (h : Valid x) : (57155555771 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388889 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-694443 : ℤ) * x 21 + (-1388888 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_188 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_109 x h
  have r5 := rank_098 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_064 (x : Coord) (h : Valid x) : (57308333643 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (694445 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_188 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_065 (x : Coord) (h : Valid x) : (57368055827 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (694445 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_188 x h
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

theorem cut_066 (x : Coord) (h : Valid x) : (57368055845 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (694445 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694445 : ℤ) * x 18 + (-2777778 : ℤ) * x 21 + (-1388886 : ℤ) * x 22 + (8333288 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_188 x h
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

theorem cut_067 (x : Coord) (h : Valid x) : (56475000285 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-16666640 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-4861111 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (4861111 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (16666640 : ℤ) * x 26 + (29166682 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_191 x h
  have r1 := rank_142 x h
  have r2 := rank_118 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_068 (x : Coord) (h : Valid x) : (56739583576 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-16666640 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-4861111 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (2777778 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (29166682 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_191 x h
  have r1 := rank_142 x h
  have r2 := rank_123 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_069 (x : Coord) (h : Valid x) : (56947222460 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (-694444 : ℤ) * x 11 + (2777778 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (29166682 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_191 x h
  have r1 := rank_142 x h
  have r2 := rank_124 x h
  have r3 := rank_113 x h
  have r4 := rank_107 x h
  have r5 := rank_100 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_070 (x : Coord) (h : Valid x) : (57215972417 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (-694444 : ℤ) * x 11 + (694445 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_191 x h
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

theorem cut_071 (x : Coord) (h : Valid x) : (57275000157 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (-1388889 : ℤ) * x 10 + (694445 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_191 x h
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

theorem cut_072 (x : Coord) (h : Valid x) : (57077083667 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (1388890 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (29166682 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_124 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_073 (x : Coord) (h : Valid x) : (57135416963 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388888 : ℤ) * x 17 + (1388890 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (29166682 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_124 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_098 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_074 (x : Coord) (h : Valid x) : (57345833624 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (-694443 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_075 (x : Coord) (h : Valid x) : (57404166902 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388888 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-694443 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_098 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_076 (x : Coord) (h : Valid x) : (57404166920 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1388888 : ℤ) * x 17 + (-694443 : ℤ) * x 21 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (41666723 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_128 x h
  have r3 := rank_113 x h
  have r4 := rank_105 x h
  have r5 := rank_098 x h
  have r6 := rank_069 x h
  have r7 := rank_056 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_077 (x : Coord) (h : Valid x) : (57439585766 : ℤ) ≤ (-41666723 : ℤ) * x 0 + (-29166681 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638845 : ℤ) * x 3 + (694444 : ℤ) * x 6 + (-1388890 : ℤ) * x 7 + (-694444 : ℤ) * x 10 + (-1388888 : ℤ) * x 11 + (1388889 : ℤ) * x 17 + (694444 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (-57 : ℤ) * x 24 + (7638844 : ℤ) * x 25 + (18749993 : ℤ) * x 26 + (31250033 : ℤ) * x 27 + (43750075 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_097 x h
  have r5 := rank_097 x h
  have r6 := rank_085 x h
  have r7 := rank_075 x h
  have r8 := rank_005 x h
  have r9 := rank_000 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_078 (x : Coord) (h : Valid x) : (57556944774 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2777778 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_045 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

theorem cut_079 (x : Coord) (h : Valid x) : (57556944792 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-7638843 : ℤ) * x 3 + (-2083334 : ℤ) * x 7 + (-694444 : ℤ) * x 11 + (1388888 : ℤ) * x 17 + (694444 : ℤ) * x 18 + (-2777778 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (7638844 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_192 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_099 x h
  have r5 := rank_097 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_050 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

end LeapsInBounds.Proofs.Golomb586Case1Direct
