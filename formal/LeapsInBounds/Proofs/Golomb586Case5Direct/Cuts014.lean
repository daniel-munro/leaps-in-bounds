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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0280 (x : Coord) (h : Valid x) : (352719 : ℤ) ≤ (-274 : ℤ) * x 0 + (-194 : ℤ) * x 1 + (-114 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (20 : ℤ) * x 14 + (29 : ℤ) * x 21 + (35 : ℤ) * x 25 + (103 : ℤ) * x 26 + (182 : ℤ) * x 27 + (256 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_101 x h
  have r2 := rank5_0234 x h
  have r3 := rank5_0242 x h
  have r4 := rank_121 x h
  have r5 := rank_150 x h
  have r6 := rank5_0878 x h
  have r7 := rank5_0954 x h
  linear_combination 2 * r0 + 7 * r1 + 1 * r2 + 6 * r3 + 11 * r4 + 5 * r5 + 7 * r6 + 1 * r7

theorem cut5_0281 (x : Coord) (h : Valid x) : (795359 : ℤ) ≤ (-588 : ℤ) * x 0 + (-404 : ℤ) * x 1 + (-220 : ℤ) * x 2 + (-86 : ℤ) * x 3 + (-61 : ℤ) * x 7 + (-56 : ℤ) * x 9 + (61 : ℤ) * x 21 + (92 : ℤ) * x 25 + (245 : ℤ) * x 26 + (429 : ℤ) * x 27 + (588 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_118 x h
  have r4 := rank5_0713 x h
  have r5 := rank5_0826 x h
  linear_combination 2 * r0 + 22 * r1 + 12 * r2 + 25 * r3 + 6 * r4 + 25 * r5

theorem cut5_0282 (x : Coord) (h : Valid x) : (4182217 : ℤ) ≤ (-3015 : ℤ) * x 0 + (-2111 : ℤ) * x 1 + (-1322 : ℤ) * x 2 + (-446 : ℤ) * x 3 + (-412 : ℤ) * x 7 + (-320 : ℤ) * x 19 + (440 : ℤ) * x 21 + (452 : ℤ) * x 25 + (1350 : ℤ) * x 26 + (2254 : ℤ) * x 27 + (3130 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0713 x h
  have r5 := rank5_0821 x h
  have r6 := rank_171 x h
  have r7 := rank5_0875 x h
  have r8 := rank_180 x h
  have r9 := rank5_1055 x h
  linear_combination 2 * r0 + 112 * r1 + 130 * r2 + 28 * r3 + 6 * r4 + 28 * r5 + 34 * r6 + 81 * r7 + 3 * r8 + 28 * r9

theorem cut5_0283 (x : Coord) (h : Valid x) : (275132 : ℤ) ≤ (-204 : ℤ) * x 0 + (-149 : ℤ) * x 1 + (-85 : ℤ) * x 2 + (-24 : ℤ) * x 3 + (1 : ℤ) * x 7 + (-26 : ℤ) * x 9 + (23 : ℤ) * x 21 + (32 : ℤ) * x 25 + (85 : ℤ) * x 26 + (143 : ℤ) * x 27 + (204 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_120 x h
  have r4 := rank_157 x h
  have r5 := rank5_0764 x h
  have r6 := rank5_0783 x h
  have r7 := rank5_0826 x h
  linear_combination 2 * r0 + 6 * r1 + 4 * r2 + 9 * r3 + 2 * r4 + 4 * r5 + 2 * r6 + 3 * r7

theorem cut5_0284 (x : Coord) (h : Valid x) : (276106 : ℤ) ≤ (-204 : ℤ) * x 0 + (-149 : ℤ) * x 1 + (-85 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (-24 : ℤ) * x 9 + (25 : ℤ) * x 21 + (32 : ℤ) * x 25 + (85 : ℤ) * x 26 + (143 : ℤ) * x 27 + (204 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_120 x h
  have r4 := rank5_0713 x h
  have r5 := rank5_0764 x h
  have r6 := rank5_0784 x h
  have r7 := rank5_0826 x h
  linear_combination 2 * r0 + 6 * r1 + 4 * r2 + 9 * r3 + 2 * r4 + 4 * r5 + 2 * r6 + 3 * r7

theorem cut5_0285 (x : Coord) (h : Valid x) : (275132 : ℤ) ≤ (-204 : ℤ) * x 0 + (-140 : ℤ) * x 1 + (-85 : ℤ) * x 2 + (-24 : ℤ) * x 3 + (-8 : ℤ) * x 7 + (-26 : ℤ) * x 9 + (14 : ℤ) * x 21 + (32 : ℤ) * x 25 + (94 : ℤ) * x 26 + (143 : ℤ) * x 27 + (204 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_124 x h
  have r4 := rank_157 x h
  have r5 := rank5_0764 x h
  have r6 := rank5_0783 x h
  have r7 := rank5_0826 x h
  linear_combination 2 * r0 + 6 * r1 + 4 * r2 + 9 * r3 + 2 * r4 + 4 * r5 + 2 * r6 + 3 * r7

theorem cut5_0286 (x : Coord) (h : Valid x) : (380005 : ℤ) ≤ (-295 : ℤ) * x 0 + (-207 : ℤ) * x 1 + (-124 : ℤ) * x 2 + (-38 : ℤ) * x 3 + (34 : ℤ) * x 7 + (-27 : ℤ) * x 9 + (6 : ℤ) * x 21 + (44 : ℤ) * x 25 + (129 : ℤ) * x 26 + (195 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_157 x h
  have r4 := rank5_0762 x h
  have r5 := rank5_0850 x h
  have r6 := rank_171 x h
  linear_combination 2 * r0 + 10 * r1 + 19 * r2 + 3 * r3 + 3 * r4 + 2 * r5 + 5 * r6

theorem cut5_0287 (x : Coord) (h : Valid x) : (382092 : ℤ) ≤ (-300 : ℤ) * x 0 + (-212 : ℤ) * x 1 + (-126 : ℤ) * x 2 + (-38 : ℤ) * x 3 + (34 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (6 : ℤ) * x 21 + (44 : ℤ) * x 25 + (129 : ℤ) * x 26 + (195 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_157 x h
  have r4 := rank5_0762 x h
  have r5 := rank5_0851 x h
  have r6 := rank_173 x h
  linear_combination 2 * r0 + 10 * r1 + 19 * r2 + 3 * r3 + 3 * r4 + 2 * r5 + 5 * r6

theorem cut5_0288 (x : Coord) (h : Valid x) : (686605 : ℤ) ≤ (-503 : ℤ) * x 0 + (-349 : ℤ) * x 1 + (-225 : ℤ) * x 2 + (-71 : ℤ) * x 3 + (-29 : ℤ) * x 6 + (-35 : ℤ) * x 7 + (67 : ℤ) * x 21 + (98 : ℤ) * x 25 + (195 : ℤ) * x 26 + (349 : ℤ) * x 27 + (503 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_102 x h
  have r3 := rank_111 x h
  have r4 := rank_119 x h
  have r5 := rank_148 x h
  have r6 := rank_180 x h
  have r7 := rank_191 x h
  linear_combination 2 * r0 + 3 * r1 + 7 * r2 + 11 * r3 + 30 * r4 + 6 * r5 + 2 * r6 + 16 * r7

theorem cut5_0289 (x : Coord) (h : Valid x) : (912103 : ℤ) ≤ (-659 : ℤ) * x 0 + (-495 : ℤ) * x 1 + (-297 : ℤ) * x 2 + (-95 : ℤ) * x 3 + (-54 : ℤ) * x 6 + (-6 : ℤ) * x 7 + (97 : ℤ) * x 21 + (134 : ℤ) * x 25 + (259 : ℤ) * x 26 + (457 : ℤ) * x 27 + (659 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0173 x h
  have r3 := rank_111 x h
  have r4 := rank_120 x h
  have r5 := rank_146 x h
  have r6 := rank5_0678 x h
  have r7 := rank5_0799 x h
  have r8 := rank_180 x h
  have r9 := rank_191 x h
  have r10 := rank5_0941 x h
  linear_combination 2 * r0 + 3 * r1 + 7 * r2 + 19 * r3 + 38 * r4 + 3 * r5 + 3 * r6 + 4 * r7 + 2 * r8 + 17 * r9 + 3 * r10

theorem cut5_0290 (x : Coord) (h : Valid x) : (316501 : ℤ) ≤ (-238 : ℤ) * x 0 + (-174 : ℤ) * x 1 + (-102 : ℤ) * x 2 + (-31 : ℤ) * x 3 + (-8 : ℤ) * x 7 + (32 : ℤ) * x 21 + (-8 : ℤ) * x 22 + (31 : ℤ) * x 25 + (94 : ℤ) * x 26 + (166 : ℤ) * x 27 + (238 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_100 x h
  have r2 := rank_102 x h
  have r3 := rank_113 x h
  have r4 := rank5_0269 x h
  have r5 := rank5_0290 x h
  have r6 := rank_120 x h
  have r7 := rank_148 x h
  have r8 := rank5_0677 x h
  have r9 := rank5_0679 x h
  have r10 := rank_180 x h
  have r11 := rank5_0980 x h
  have r12 := rank5_1055 x h
  linear_combination 2 * r0 + 4 * r1 + 2 * r2 + 4 * r3 + 3 * r4 + 1 * r5 + 8 * r6 + 3 * r7 + 1 * r8 + 1 * r9 + 5 * r10 + 1 * r11 + 1 * r12

theorem cut5_0291 (x : Coord) (h : Valid x) : (236211 : ℤ) ≤ (-186 : ℤ) * x 0 + (-132 : ℤ) * x 1 + (-79 : ℤ) * x 2 + (-27 : ℤ) * x 3 + (12 : ℤ) * x 7 + (15 : ℤ) * x 16 + (4 : ℤ) * x 21 + (26 : ℤ) * x 25 + (78 : ℤ) * x 26 + (118 : ℤ) * x 27 + (171 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0618 x h
  have r5 := rank5_0707 x h
  have r6 := rank5_0767 x h
  have r7 := rank5_0778 x h
  have r8 := rank5_0903 x h
  linear_combination 2 * r0 + 5 * r1 + 2 * r2 + 9 * r3 + 1 * r4 + 2 * r5 + 3 * r6 + 2 * r7 + 1 * r8

theorem cut5_0292 (x : Coord) (h : Valid x) : (238578 : ℤ) ≤ (-186 : ℤ) * x 0 + (-132 : ℤ) * x 1 + (-79 : ℤ) * x 2 + (-27 : ℤ) * x 3 + (12 : ℤ) * x 7 + (15 : ℤ) * x 16 + (-14 : ℤ) * x 21 + (26 : ℤ) * x 25 + (78 : ℤ) * x 26 + (127 : ℤ) * x 27 + (180 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0618 x h
  have r5 := rank5_0707 x h
  have r6 := rank5_0767 x h
  have r7 := rank5_0778 x h
  have r8 := rank5_0903 x h
  linear_combination 2 * r0 + 5 * r1 + 2 * r2 + 9 * r3 + 1 * r4 + 2 * r5 + 3 * r6 + 2 * r7 + 1 * r8

theorem cut5_0293 (x : Coord) (h : Valid x) : (466477 : ℤ) ≤ (-350 : ℤ) * x 0 + (-242 : ℤ) * x 1 + (-147 : ℤ) * x 2 + (-40 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (-34 : ℤ) * x 13 + (-11 : ℤ) * x 21 + (61 : ℤ) * x 25 + (149 : ℤ) * x 26 + (256 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank5_0066 x h
  have r1 := rank5_0104 x h
  have r2 := rank5_0153 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank5_0530 x h
  have r7 := rank5_0636 x h
  have r8 := rank5_0709 x h
  have r9 := rank5_0936 x h
  have r10 := rank5_0977 x h
  have r11 := rank5_0978 x h
  have r12 := rank5_1013 x h
  linear_combination 2 * r0 + 2 * r1 + 11 * r2 + 1 * r3 + 5 * r4 + 13 * r5 + 3 * r6 + 1 * r7 + 6 * r8 + 2 * r9 + 3 * r10 + 4 * r11 + 1 * r12

theorem cut5_0294 (x : Coord) (h : Valid x) : (1096165 : ℤ) ≤ (-809 : ℤ) * x 0 + (-561 : ℤ) * x 1 + (-320 : ℤ) * x 2 + (-110 : ℤ) * x 3 + (-94 : ℤ) * x 7 + (-48 : ℤ) * x 21 + (-40 : ℤ) * x 22 + (164 : ℤ) * x 25 + (358 : ℤ) * x 26 + (606 : ℤ) * x 27 + (854 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_108 x h
  have r3 := rank5_0266 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  linear_combination 2 * r0 + 2 * r1 + 26 * r2 + 7 * r3 + 9 * r4 + 38 * r5 + 14 * r6 + 26 * r7

theorem cut5_0295 (x : Coord) (h : Valid x) : (307832 : ℤ) ≤ (-233 : ℤ) * x 0 + (-165 : ℤ) * x 1 + (-102 : ℤ) * x 2 + (-34 : ℤ) * x 3 + (-22 : ℤ) * x 7 + (29 : ℤ) * x 9 + (-2 : ℤ) * x 21 + (40 : ℤ) * x 25 + (102 : ℤ) * x 26 + (162 : ℤ) * x 27 + (225 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0349 x h
  have r4 := rank_133 x h
  have r5 := rank5_0770 x h
  have r6 := rank5_0772 x h
  have r7 := rank_167 x h
  linear_combination 2 * r0 + 6 * r1 + 2 * r2 + 6 * r3 + 5 * r4 + 6 * r5 + 2 * r6 + 5 * r7

theorem cut5_0296 (x : Coord) (h : Valid x) : (534294 : ℤ) ≤ (-414 : ℤ) * x 0 + (-294 : ℤ) * x 1 + (-174 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (-23 : ℤ) * x 7 + (46 : ℤ) * x 9 + (15 : ℤ) * x 21 + (57 : ℤ) * x 25 + (174 : ℤ) * x 26 + (275 : ℤ) * x 27 + (395 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank5_0201 x h
  have r3 := rank_113 x h
  have r4 := rank_138 x h
  have r5 := rank5_0772 x h
  have r6 := rank_165 x h
  have r7 := rank5_0949 x h
  linear_combination 2 * r0 + 11 * r1 + 3 * r2 + 16 * r3 + 6 * r4 + 2 * r5 + 17 * r6 + 3 * r7

theorem cut5_0297 (x : Coord) (h : Valid x) : (114899 : ℤ) ≤ (-88 : ℤ) * x 0 + (-62 : ℤ) * x 1 + (-38 : ℤ) * x 2 + (-14 : ℤ) * x 3 + (2 : ℤ) * x 7 + (5 : ℤ) * x 21 + (9 : ℤ) * x 23 + (12 : ℤ) * x 25 + (35 : ℤ) * x 26 + (58 : ℤ) * x 27 + (81 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0125 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank5_0623 x h
  have r5 := rank5_0785 x h
  have r6 := rank_167 x h
  linear_combination 2 * r0 + 1 * r1 + 2 * r2 + 3 * r3 + 1 * r4 + 2 * r5 + 2 * r6

theorem cut5_0298 (x : Coord) (h : Valid x) : (1108947 : ℤ) ≤ (-855 : ℤ) * x 0 + (-605 : ℤ) * x 1 + (-355 : ℤ) * x 2 + (-128 : ℤ) * x 3 + (-33 : ℤ) * x 7 + (119 : ℤ) * x 14 + (-17 : ℤ) * x 21 + (105 : ℤ) * x 25 + (355 : ℤ) * x 26 + (601 : ℤ) * x 27 + (813 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_094 x h
  have r2 := rank5_0147 x h
  have r3 := rank5_0148 x h
  have r4 := rank_099 x h
  have r5 := rank5_0242 x h
  have r6 := rank5_0256 x h
  have r7 := rank5_0491 x h
  have r8 := rank5_0597 x h
  have r9 := rank5_0624 x h
  have r10 := rank_150 x h
  have r11 := rank5_0878 x h
  linear_combination 2 * r0 + 3 * r1 + 1 * r2 + 22 * r3 + 1 * r4 + 24 * r5 + 3 * r6 + 22 * r7 + 4 * r8 + 14 * r9 + 6 * r10 + 23 * r11

theorem cut5_0299 (x : Coord) (h : Valid x) : (473913 : ℤ) ≤ (-363 : ℤ) * x 0 + (-257 : ℤ) * x 1 + (-151 : ℤ) * x 2 + (-45 : ℤ) * x 3 + (-21 : ℤ) * x 6 + (29 : ℤ) * x 7 + (-29 : ℤ) * x 21 + (66 : ℤ) * x 25 + (151 : ℤ) * x 26 + (257 : ℤ) * x 27 + (363 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0158 x h
  have r3 := rank5_0211 x h
  have r4 := rank_136 x h
  have r5 := rank_142 x h
  have r6 := rank_185 x h
  have r7 := rank5_0951 x h
  linear_combination 2 * r0 + 3 * r1 + 3 * r2 + 9 * r3 + 20 * r4 + 4 * r5 + 4 * r6 + 8 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
