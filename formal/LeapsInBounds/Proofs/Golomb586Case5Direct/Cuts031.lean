/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank086
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0620 (x : Coord) (h : Valid x) : (2712237 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (120 : ℤ) * x 7 + (-183 : ℤ) * x 21 + (82 : ℤ) * x 22 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1468 : ℤ) * x 27 + (2074 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0238 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 58 * r7

theorem cut5_0621 (x : Coord) (h : Valid x) : (2695751 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (-112 : ℤ) * x 7 + (-183 : ℤ) * x 21 + (-72 : ℤ) * x 22 + (438 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank5_0210 x h
  have r3 := rank_108 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_158 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 14 * r2 + 58 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 58 * r7

theorem cut5_0622 (x : Coord) (h : Valid x) : (6524672 : ℤ) ≤ (-4770 : ℤ) * x 0 + (-3324 : ℤ) * x 1 + (-1878 : ℤ) * x 2 + (-688 : ℤ) * x 3 + (-543 : ℤ) * x 7 + (-268 : ℤ) * x 15 + (-230 : ℤ) * x 21 + (961 : ℤ) * x 25 + (2134 : ℤ) * x 26 + (3580 : ℤ) * x 27 + (5026 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_101 x h
  have r4 := rank_110 x h
  have r5 := rank5_0225 x h
  have r6 := rank_113 x h
  have r7 := rank5_0477 x h
  have r8 := rank5_0483 x h
  have r9 := rank_141 x h
  have r10 := rank5_0730 x h
  have r11 := rank_191 x h
  linear_combination 5 * r0 + 5 * r1 + 49 * r2 + 58 * r3 + 35 * r4 + 35 * r5 + 47 * r6 + 198 * r7 + 58 * r8 + 35 * r9 + 35 * r10 + 163 * r11

theorem cut5_0623 (x : Coord) (h : Valid x) : (2672742 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-839 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-89 : ℤ) * x 7 + (-140 : ℤ) * x 14 + (-136 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank5_0150 x h
  have r3 := rank_097 x h
  have r4 := rank_100 x h
  have r5 := rank_112 x h
  have r6 := rank5_0480 x h
  have r7 := rank_133 x h
  have r8 := rank_161 x h
  have r9 := rank_189 x h
  have r10 := rank_191 x h
  linear_combination 5 * r0 + 5 * r1 + 58 * r2 + 2 * r3 + 12 * r4 + 12 * r5 + 35 * r6 + 81 * r7 + 35 * r8 + 46 * r9 + 12 * r10

theorem cut5_0624 (x : Coord) (h : Valid x) : (2670894 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-839 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-89 : ℤ) * x 7 + (-128 : ℤ) * x 14 + (-148 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank5_0150 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank5_0480 x h
  have r6 := rank_133 x h
  have r7 := rank_161 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 58 * r2 + 14 * r3 + 12 * r4 + 35 * r5 + 81 * r6 + 35 * r7 + 58 * r8

theorem cut5_0625 (x : Coord) (h : Valid x) : (2669844 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-54 : ℤ) * x 7 + (-93 : ℤ) * x 14 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank5_0150 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank5_0481 x h
  have r6 := rank_133 x h
  have r7 := rank_157 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 58 * r2 + 14 * r3 + 12 * r4 + 35 * r5 + 81 * r6 + 35 * r7 + 58 * r8

theorem cut5_0626 (x : Coord) (h : Valid x) : (2675409 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-54 : ℤ) * x 7 + (-128 : ℤ) * x 14 + (-148 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank5_0150 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank5_0481 x h
  have r6 := rank_133 x h
  have r7 := rank_161 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 58 * r2 + 14 * r3 + 12 * r4 + 35 * r5 + 81 * r6 + 35 * r7 + 58 * r8

theorem cut5_0627 (x : Coord) (h : Valid x) : (2718339 : ℤ) ≤ (-2051 : ℤ) * x 0 + (-1445 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (108 : ℤ) * x 7 + (-209 : ℤ) * x 14 + (-148 : ℤ) * x 21 + (447 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank5_0150 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank5_0481 x h
  have r6 := rank5_0531 x h
  have r7 := rank_161 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 58 * r2 + 14 * r3 + 12 * r4 + 35 * r5 + 81 * r6 + 35 * r7 + 58 * r8

theorem cut5_0628 (x : Coord) (h : Valid x) : (2710467 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-58 : ℤ) * x 14 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank5_0150 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 58 * r2 + 14 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 58 * r7

theorem cut5_0629 (x : Coord) (h : Valid x) : (3197426 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-91 : ℤ) * x 7 + (-182 : ℤ) * x 17 + (-83 : ℤ) * x 21 + (434 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_100 x h
  have r3 := rank5_0213 x h
  have r4 := rank_110 x h
  have r5 := rank5_0299 x h
  have r6 := rank_133 x h
  have r7 := rank5_0639 x h
  have r8 := rank_185 x h
  have r9 := rank_189 x h
  have r10 := rank_196 x h
  linear_combination 5 * r0 + 5 * r1 + 60 * r2 + 17 * r3 + 9 * r4 + 26 * r5 + 123 * r6 + 35 * r7 + 35 * r8 + 9 * r9 + 35 * r10

theorem cut5_0630 (x : Coord) (h : Valid x) : (2657738 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-54 : ℤ) * x 7 + (-58 : ℤ) * x 16 + (-183 : ℤ) * x 21 + (331 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0476 x h
  have r5 := rank_133 x h
  have r6 := rank_157 x h
  have r7 := rank5_0859 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 23 * r4 + 93 * r5 + 35 * r6 + 35 * r7 + 23 * r8

theorem cut5_0631 (x : Coord) (h : Valid x) : (2650451 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-758 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-170 : ℤ) * x 7 + (-93 : ℤ) * x 16 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0475 x h
  have r5 := rank5_0483 x h
  have r6 := rank_157 x h
  have r7 := rank5_0914 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 58 * r4 + 58 * r5 + 35 * r6 + 35 * r7 + 23 * r8

theorem cut5_0632 (x : Coord) (h : Valid x) : (2657991 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-816 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-112 : ℤ) * x 7 + (-93 : ℤ) * x 16 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0475 x h
  have r5 := rank_133 x h
  have r6 := rank_157 x h
  have r7 := rank5_0914 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 58 * r4 + 58 * r5 + 35 * r6 + 35 * r7 + 23 * r8

theorem cut5_0633 (x : Coord) (h : Valid x) : (2680727 : ℤ) ≤ (-2028 : ℤ) * x 0 + (-1422 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (62 : ℤ) * x 7 + (-93 : ℤ) * x 16 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0476 x h
  have r5 := rank_136 x h
  have r6 := rank_157 x h
  have r7 := rank5_0914 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 58 * r4 + 58 * r5 + 35 * r6 + 35 * r7 + 23 * r8

theorem cut5_0634 (x : Coord) (h : Valid x) : (2710117 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (178 : ℤ) * x 7 + (-93 : ℤ) * x 10 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank5_0689 x h
  have r7 := rank_156 x h
  have r8 := rank_187 x h
  have r9 := rank_198 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 81 * r4 + 35 * r5 + 29 * r6 + 6 * r7 + 29 * r8 + 29 * r9

theorem cut5_0635 (x : Coord) (h : Valid x) : (2613378 : ℤ) ≤ (-1912 : ℤ) * x 0 + (-1306 : ℤ) * x 1 + (-700 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-170 : ℤ) * x 7 + (-209 : ℤ) * x 9 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_157 x h
  have r6 := rank5_0863 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0636 (x : Coord) (h : Valid x) : (2628458 : ℤ) ≤ (-1912 : ℤ) * x 0 + (-1306 : ℤ) * x 1 + (-816 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-54 : ℤ) * x 7 + (-209 : ℤ) * x 9 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_157 x h
  have r6 := rank5_0863 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0637 (x : Coord) (h : Valid x) : (2658734 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-268 : ℤ) * x 3 + (-54 : ℤ) * x 7 + (-35 : ℤ) * x 9 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_157 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0638 (x : Coord) (h : Valid x) : (2674507 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (-54 : ℤ) * x 7 + (-58 : ℤ) * x 18 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_158 x h
  have r6 := rank_185 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0639 (x : Coord) (h : Valid x) : (2684773 : ℤ) ≤ (-1970 : ℤ) * x 0 + (-1364 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (-54 : ℤ) * x 7 + (-58 : ℤ) * x 11 + (-183 : ℤ) * x 21 + (366 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_158 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
