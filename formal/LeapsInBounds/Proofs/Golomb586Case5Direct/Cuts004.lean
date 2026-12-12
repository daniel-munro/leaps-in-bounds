/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0080 (x : Coord) (h : Valid x) : (231272 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (15 : ℤ) * x 7 + (1 : ℤ) * x 16 + (-17 : ℤ) * x 21 + (27 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank5_0348 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank5_0840 x h
  have r6 := rank_173 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 1 * r5 + 4 * r6

theorem cut5_0081 (x : Coord) (h : Valid x) : (231447 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (15 : ℤ) * x 7 + (-17 : ℤ) * x 21 + (1 : ℤ) * x 23 + (27 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank5_0348 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 5 * r5

theorem cut5_0082 (x : Coord) (h : Valid x) : (303889 : ℤ) ≤ (-235 : ℤ) * x 0 + (-167 : ℤ) * x 1 + (-99 : ℤ) * x 2 + (-34 : ℤ) * x 3 + (13 : ℤ) * x 7 + (6 : ℤ) * x 9 + (-14 : ℤ) * x 21 + (31 : ℤ) * x 25 + (99 : ℤ) * x 26 + (166 : ℤ) * x 27 + (234 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank5_0772 x h
  have r6 := rank_173 x h
  linear_combination 1 * r0 + 8 * r1 + 3 * r2 + 11 * r3 + 3 * r4 + 1 * r5 + 7 * r6

theorem cut5_0083 (x : Coord) (h : Valid x) : (487029 : ℤ) ≤ (-375 : ℤ) * x 0 + (-267 : ℤ) * x 1 + (-159 : ℤ) * x 2 + (-54 : ℤ) * x 3 + (-19 : ℤ) * x 7 + (38 : ℤ) * x 9 + (15 : ℤ) * x 21 + (54 : ℤ) * x 25 + (159 : ℤ) * x 26 + (250 : ℤ) * x 27 + (358 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank5_0772 x h
  have r7 := rank_165 x h
  have r8 := rank5_0949 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 3 * r4 + 3 * r5 + 1 * r6 + 16 * r7 + 3 * r8

theorem cut5_0084 (x : Coord) (h : Valid x) : (738774 : ℤ) ≤ (-536 : ℤ) * x 0 + (-370 : ℤ) * x 1 + (-223 : ℤ) * x 2 + (-85 : ℤ) * x 3 + (-87 : ℤ) * x 7 + (3 : ℤ) * x 21 + (52 : ℤ) * x 23 + (85 : ℤ) * x 25 + (241 : ℤ) * x 26 + (384 : ℤ) * x 27 + (536 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0074 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0427 x h
  have r5 := rank5_0458 x h
  have r6 := rank_148 x h
  have r7 := rank5_0793 x h
  have r8 := rank_191 x h
  have r9 := rank5_0951 x h
  linear_combination 1 * r0 + 14 * r1 + 4 * r2 + 15 * r3 + 4 * r4 + 14 * r5 + 2 * r6 + 19 * r7 + 4 * r8 + 6 * r9

theorem cut5_0085 (x : Coord) (h : Valid x) : (80952 : ℤ) ≤ (-62 : ℤ) * x 0 + (-44 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (7 : ℤ) * x 7 + (-9 : ℤ) * x 21 + (7 : ℤ) * x 23 + (9 : ℤ) * x 25 + (26 : ℤ) * x 26 + (44 : ℤ) * x 27 + (60 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0072 x h
  have r2 := rank_136 x h
  have r3 := rank_158 x h
  have r4 := rank5_0820 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 1 * r3 + 2 * r4

theorem cut5_0086 (x : Coord) (h : Valid x) : (172532 : ℤ) ≤ (-143 : ℤ) * x 0 + (-99 : ℤ) * x 1 + (-56 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (18 : ℤ) * x 5 + (14 : ℤ) * x 7 + (-15 : ℤ) * x 21 + (15 : ℤ) * x 25 + (55 : ℤ) * x 26 + (99 : ℤ) * x 27 + (135 : ℤ) * x 28 := by
  have r0 := rank5_0072 x h
  have r1 := rank5_0128 x h
  have r2 := rank_136 x h
  have r3 := rank5_0511 x h
  have r4 := rank_158 x h
  have r5 := rank5_0820 x h
  linear_combination 1 * r0 + 7 * r1 + 2 * r2 + 7 * r3 + 4 * r4 + 1 * r5

theorem cut5_0087 (x : Coord) (h : Valid x) : (258806 : ℤ) ≤ (-199 : ℤ) * x 0 + (-141 : ℤ) * x 1 + (-83 : ℤ) * x 2 + (-32 : ℤ) * x 3 + (22 : ℤ) * x 13 + (-15 : ℤ) * x 21 + (29 : ℤ) * x 25 + (83 : ℤ) * x 26 + (140 : ℤ) * x 27 + (196 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank5_0235 x h
  have r4 := rank5_0243 x h
  have r5 := rank5_0472 x h
  have r6 := rank5_0488 x h
  have r7 := rank5_0702 x h
  have r8 := rank_177 x h
  have r9 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 5 * r2 + 1 * r3 + 2 * r4 + 5 * r5 + 5 * r6 + 4 * r7 + 2 * r8 + 3 * r9

theorem cut5_0088 (x : Coord) (h : Valid x) : (365526 : ℤ) ≤ (-269 : ℤ) * x 0 + (-187 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (-18 : ℤ) * x 7 + (-19 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0089 (x : Coord) (h : Valid x) : (363382 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (32 : ℤ) * x 21 + (3 : ℤ) * x 22 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (266 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0246 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_176 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0090 (x : Coord) (h : Valid x) : (360952 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 15 + (32 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0400 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 9 * r4 + 5 * r5 + 4 * r6 + 9 * r7

theorem cut5_0091 (x : Coord) (h : Valid x) : (362113 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 10 + (32 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_175 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0092 (x : Coord) (h : Valid x) : (368739 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 11 + (18 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0093 (x : Coord) (h : Valid x) : (364033 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-3 : ℤ) * x 16 + (35 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_176 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0094 (x : Coord) (h : Valid x) : (362878 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (-9 : ℤ) * x 6 + (19 : ℤ) * x 7 + (32 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0173 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_175 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0095 (x : Coord) (h : Valid x) : (364912 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (10 : ℤ) * x 7 + (9 : ℤ) * x 13 + (32 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0388 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 9 * r4 + 5 * r5 + 4 * r6 + 9 * r7

theorem cut5_0096 (x : Coord) (h : Valid x) : (364471 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (10 : ℤ) * x 7 + (9 : ℤ) * x 11 + (32 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_176 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0097 (x : Coord) (h : Valid x) : (366073 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (10 : ℤ) * x 7 + (9 : ℤ) * x 18 + (32 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0098 (x : Coord) (h : Valid x) : (365884 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (10 : ℤ) * x 7 + (32 : ℤ) * x 21 + (18 : ℤ) * x 22 + (37 : ℤ) * x 25 + (102 : ℤ) * x 26 + (184 : ℤ) * x 27 + (266 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_106 x h
  have r3 := rank5_0232 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0099 (x : Coord) (h : Valid x) : (367704 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (10 : ℤ) * x 7 + (18 : ℤ) * x 21 + (18 : ℤ) * x 22 + (37 : ℤ) * x 25 + (116 : ℤ) * x 26 + (184 : ℤ) * x 27 + (266 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_106 x h
  have r3 := rank5_0232 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
