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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank085
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank124
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0320 (x : Coord) (h : Valid x) : (389386 : ℤ) ≤ (-288 : ℤ) * x 0 + (-200 : ℤ) * x 1 + (-126 : ℤ) * x 2 + (-47 : ℤ) * x 3 + (-17 : ℤ) * x 7 + (18 : ℤ) * x 14 + (-29 : ℤ) * x 21 + (47 : ℤ) * x 25 + (126 : ℤ) * x 26 + (214 : ℤ) * x 27 + (302 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0133 x h
  have r2 := rank5_0147 x h
  have r3 := rank_098 x h
  have r4 := rank5_0256 x h
  have r5 := rank_133 x h
  have r6 := rank5_0491 x h
  have r7 := rank5_0703 x h
  have r8 := rank5_0846 x h
  have r9 := rank_180 x h
  have r10 := rank_192 x h
  linear_combination 2 * r0 + 2 * r1 + 3 * r2 + 5 * r3 + 2 * r4 + 14 * r5 + 2 * r6 + 6 * r7 + 3 * r8 + 2 * r9 + 3 * r10

theorem cut5_0321 (x : Coord) (h : Valid x) : (308119 : ℤ) ≤ (-231 : ℤ) * x 0 + (-159 : ℤ) * x 1 + (-94 : ℤ) * x 2 + (-28 : ℤ) * x 3 + (-22 : ℤ) * x 7 + (8 : ℤ) * x 21 + (-22 : ℤ) * x 22 + (38 : ℤ) * x 25 + (100 : ℤ) * x 26 + (172 : ℤ) * x 27 + (238 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_111 x h
  have r2 := rank5_0266 x h
  have r3 := rank_113 x h
  have r4 := rank5_0458 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  have r7 := rank5_0951 x h
  linear_combination 2 * r0 + 4 * r1 + 7 * r2 + 5 * r3 + 6 * r4 + 6 * r5 + 4 * r6 + 2 * r7

theorem cut5_0322 (x : Coord) (h : Valid x) : (655038 : ℤ) ≤ (-492 : ℤ) * x 0 + (-344 : ℤ) * x 1 + (-214 : ℤ) * x 2 + (-80 : ℤ) * x 3 + (-52 : ℤ) * x 7 + (67 : ℤ) * x 13 + (18 : ℤ) * x 21 + (66 : ℤ) * x 25 + (214 : ℤ) * x 26 + (341 : ℤ) * x 27 + (476 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_098 x h
  have r2 := rank5_0178 x h
  have r3 := rank5_0243 x h
  have r4 := rank5_0244 x h
  have r5 := rank5_0259 x h
  have r6 := rank5_0424 x h
  have r7 := rank5_0596 x h
  have r8 := rank5_0668 x h
  have r9 := rank_169 x h
  have r10 := rank_181 x h
  linear_combination 2 * r0 + 14 * r1 + 1 * r2 + 7 * r3 + 5 * r4 + 1 * r5 + 18 * r6 + 3 * r7 + 8 * r8 + 1 * r9 + 14 * r10

theorem cut5_0323 (x : Coord) (h : Valid x) : (717770 : ℤ) ≤ (-538 : ℤ) * x 0 + (-374 : ℤ) * x 1 + (-210 : ℤ) * x 2 + (-74 : ℤ) * x 3 + (-68 : ℤ) * x 7 + (22 : ℤ) * x 11 + (-10 : ℤ) * x 21 + (74 : ℤ) * x 25 + (238 : ℤ) * x 26 + (402 : ℤ) * x 27 + (538 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0458 x h
  have r4 := rank5_0660 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank5_0868 x h
  linear_combination 2 * r0 + 20 * r1 + 6 * r2 + 28 * r3 + 1 * r4 + 7 * r5 + 17 * r6 + 1 * r7

theorem cut5_0324 (x : Coord) (h : Valid x) : (725022 : ℤ) ≤ (-538 : ℤ) * x 0 + (-374 : ℤ) * x 1 + (-238 : ℤ) * x 2 + (-74 : ℤ) * x 3 + (-40 : ℤ) * x 7 + (22 : ℤ) * x 11 + (-38 : ℤ) * x 21 + (74 : ℤ) * x 25 + (238 : ℤ) * x 26 + (402 : ℤ) * x 27 + (566 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank5_0660 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank5_0868 x h
  linear_combination 2 * r0 + 20 * r1 + 6 * r2 + 28 * r3 + 1 * r4 + 7 * r5 + 17 * r6 + 1 * r7

theorem cut5_0325 (x : Coord) (h : Valid x) : (732386 : ℤ) ≤ (-566 : ℤ) * x 0 + (-402 : ℤ) * x 1 + (-238 : ℤ) * x 2 + (-74 : ℤ) * x 3 + (16 : ℤ) * x 7 + (22 : ℤ) * x 11 + (-38 : ℤ) * x 21 + (74 : ℤ) * x 25 + (238 : ℤ) * x 26 + (402 : ℤ) * x 27 + (566 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0660 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank5_0868 x h
  linear_combination 2 * r0 + 20 * r1 + 6 * r2 + 28 * r3 + 1 * r4 + 7 * r5 + 17 * r6 + 1 * r7

theorem cut5_0326 (x : Coord) (h : Valid x) : (723458 : ℤ) ≤ (-535 : ℤ) * x 0 + (-371 : ℤ) * x 1 + (-220 : ℤ) * x 2 + (-78 : ℤ) * x 3 + (-78 : ℤ) * x 7 + (30 : ℤ) * x 21 + (58 : ℤ) * x 22 + (78 : ℤ) * x 25 + (238 : ℤ) * x 26 + (357 : ℤ) * x 27 + (521 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_104 x h
  have r2 := rank5_0238 x h
  have r3 := rank5_0239 x h
  have r4 := rank_123 x h
  have r5 := rank5_0685 x h
  have r6 := rank5_0803 x h
  have r7 := rank_177 x h
  have r8 := rank_180 x h
  have r9 := rank5_0993 x h
  linear_combination 2 * r0 + 20 * r1 + 12 * r2 + 2 * r3 + 18 * r4 + 4 * r5 + 13 * r6 + 5 * r7 + 2 * r8 + 4 * r9

theorem cut5_0327 (x : Coord) (h : Valid x) : (527600 : ℤ) ≤ (-412 : ℤ) * x 0 + (-292 : ℤ) * x 1 + (-172 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (4 : ℤ) * x 7 + (38 : ℤ) * x 11 + (14 : ℤ) * x 21 + (52 : ℤ) * x 25 + (172 : ℤ) * x 26 + (276 : ℤ) * x 27 + (384 : ℤ) * x 28 := by
  have r0 := rank5_0077 x h
  have r1 := rank_098 x h
  have r2 := rank5_0247 x h
  have r3 := rank_127 x h
  have r4 := rank5_0621 x h
  have r5 := rank5_0660 x h
  have r6 := rank_148 x h
  have r7 := rank_174 x h
  have r8 := rank5_0869 x h
  linear_combination 2 * r0 + 12 * r1 + 10 * r2 + 16 * r3 + 2 * r4 + 5 * r5 + 1 * r6 + 5 * r7 + 7 * r8

theorem cut5_0328 (x : Coord) (h : Valid x) : (1027199 : ℤ) ≤ (-765 : ℤ) * x 0 + (-529 : ℤ) * x 1 + (-330 : ℤ) * x 2 + (-94 : ℤ) * x 3 + (-26 : ℤ) * x 7 + (-84 : ℤ) * x 17 + (-10 : ℤ) * x 21 + (130 : ℤ) * x 25 + (340 : ℤ) * x 26 + (566 : ℤ) * x 27 + (802 : ℤ) * x 28 := by
  have r0 := rank5_0080 x h
  have r1 := rank5_0091 x h
  have r2 := rank_100 x h
  have r3 := rank5_0213 x h
  have r4 := rank5_0299 x h
  have r5 := rank_133 x h
  have r6 := rank5_0638 x h
  have r7 := rank5_0639 x h
  have r8 := rank_196 x h
  have r9 := rank5_1009 x h
  linear_combination 2 * r0 + 4 * r1 + 16 * r2 + 12 * r3 + 12 * r4 + 34 * r5 + 3 * r6 + 11 * r7 + 14 * r8 + 10 * r9

theorem cut5_0329 (x : Coord) (h : Valid x) : (656989 : ℤ) ≤ (-485 : ℤ) * x 0 + (-337 : ℤ) * x 1 + (-214 : ℤ) * x 2 + (-66 : ℤ) * x 3 + (-16 : ℤ) * x 7 + (-42 : ℤ) * x 17 + (-14 : ℤ) * x 21 + (88 : ℤ) * x 25 + (214 : ℤ) * x 26 + (362 : ℤ) * x 27 + (510 : ℤ) * x 28 := by
  have r0 := rank5_0080 x h
  have r1 := rank_100 x h
  have r2 := rank5_0213 x h
  have r3 := rank5_0299 x h
  have r4 := rank_133 x h
  have r5 := rank5_0638 x h
  have r6 := rank5_0639 x h
  have r7 := rank_185 x h
  have r8 := rank_196 x h
  linear_combination 2 * r0 + 12 * r1 + 6 * r2 + 6 * r3 + 24 * r4 + 1 * r5 + 7 * r6 + 8 * r7 + 8 * r8

theorem cut5_0330 (x : Coord) (h : Valid x) : (575535 : ℤ) ≤ (-447 : ℤ) * x 0 + (-317 : ℤ) * x 1 + (-187 : ℤ) * x 2 + (-60 : ℤ) * x 3 + (37 : ℤ) * x 7 + (-35 : ℤ) * x 14 + (31 : ℤ) * x 21 + (75 : ℤ) * x 25 + (187 : ℤ) * x 26 + (293 : ℤ) * x 27 + (423 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0150 x h
  have r2 := rank5_0169 x h
  have r3 := rank5_0173 x h
  have r4 := rank_112 x h
  have r5 := rank5_0441 x h
  have r6 := rank_127 x h
  have r7 := rank_161 x h
  have r8 := rank_177 x h
  have r9 := rank_191 x h
  have r10 := rank5_0946 x h
  linear_combination 2 * r0 + 5 * r1 + 7 * r2 + 3 * r3 + 4 * r4 + 8 * r5 + 16 * r6 + 8 * r7 + 2 * r8 + 7 * r9 + 3 * r10

theorem cut5_0331 (x : Coord) (h : Valid x) : (218715 : ℤ) ≤ (-167 : ℤ) * x 0 + (-115 : ℤ) * x 1 + (-70 : ℤ) * x 2 + (-18 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (-20 : ℤ) * x 20 + (6 : ℤ) * x 21 + (22 : ℤ) * x 25 + (70 : ℤ) * x 26 + (122 : ℤ) * x 27 + (174 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0327 x h
  have r3 := rank5_0651 x h
  have r4 := rank5_0666 x h
  have r5 := rank_148 x h
  have r6 := rank_185 x h
  linear_combination 2 * r0 + 6 * r1 + 6 * r2 + 6 * r3 + 1 * r4 + 1 * r5 + 4 * r6

theorem cut5_0332 (x : Coord) (h : Valid x) : (320065 : ℤ) ≤ (-239 : ℤ) * x 0 + (-163 : ℤ) * x 1 + (-106 : ℤ) * x 2 + (-30 : ℤ) * x 3 + (-14 : ℤ) * x 7 + (16 : ℤ) * x 21 + (-36 : ℤ) * x 22 + (30 : ℤ) * x 25 + (106 : ℤ) * x 26 + (180 : ℤ) * x 27 + (256 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank5_0269 x h
  have r4 := rank_148 x h
  have r5 := rank5_0796 x h
  have r6 := rank_173 x h
  have r7 := rank_177 x h
  linear_combination 2 * r0 + 17 * r1 + 3 * r2 + 2 * r3 + 8 * r4 + 2 * r5 + 2 * r6 + 2 * r7

theorem cut5_0333 (x : Coord) (h : Valid x) : (717770 : ℤ) ≤ (-538 : ℤ) * x 0 + (-402 : ℤ) * x 1 + (-238 : ℤ) * x 2 + (-74 : ℤ) * x 3 + (10 : ℤ) * x 7 + (-22 : ℤ) * x 17 + (68 : ℤ) * x 21 + (74 : ℤ) * x 25 + (210 : ℤ) * x 26 + (374 : ℤ) * x 27 + (538 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_120 x h
  have r4 := rank5_0639 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_183 x h
  linear_combination 2 * r0 + 20 * r1 + 6 * r2 + 28 * r3 + 1 * r4 + 7 * r5 + 17 * r6 + 1 * r7

theorem cut5_0334 (x : Coord) (h : Valid x) : (721382 : ℤ) ≤ (-566 : ℤ) * x 0 + (-402 : ℤ) * x 1 + (-238 : ℤ) * x 2 + (-74 : ℤ) * x 3 + (38 : ℤ) * x 7 + (-22 : ℤ) * x 17 + (68 : ℤ) * x 21 + (74 : ℤ) * x 25 + (210 : ℤ) * x 26 + (374 : ℤ) * x 27 + (538 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank5_0639 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_183 x h
  linear_combination 2 * r0 + 20 * r1 + 6 * r2 + 28 * r3 + 1 * r4 + 7 * r5 + 17 * r6 + 1 * r7

theorem cut5_0335 (x : Coord) (h : Valid x) : (228970 : ℤ) ≤ (-178 : ℤ) * x 0 + (-126 : ℤ) * x 1 + (-74 : ℤ) * x 2 + (-22 : ℤ) * x 3 + (17 : ℤ) * x 7 + (-8 : ℤ) * x 12 + (-15 : ℤ) * x 21 + (28 : ℤ) * x 25 + (74 : ℤ) * x 26 + (126 : ℤ) * x 27 + (178 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank5_0155 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank_156 x h
  have r7 := rank_157 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0951 x h
  linear_combination 2 * r0 + 2 * r1 + 3 * r2 + 1 * r3 + 9 * r4 + 1 * r5 + 1 * r6 + 2 * r7 + 4 * r8 + 1 * r9

theorem cut5_0336 (x : Coord) (h : Valid x) : (352509 : ℤ) ≤ (-274 : ℤ) * x 0 + (-194 : ℤ) * x 1 + (-114 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (-17 : ℤ) * x 5 + (24 : ℤ) * x 7 + (33 : ℤ) * x 21 + (39 : ℤ) * x 25 + (100 : ℤ) * x 26 + (180 : ℤ) * x 27 + (260 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0098 x h
  have r2 := rank5_0138 x h
  have r3 := rank_100 x h
  have r4 := rank5_0287 x h
  have r5 := rank5_0333 x h
  have r6 := rank_121 x h
  have r7 := rank_148 x h
  have r8 := rank5_0840 x h
  have r9 := rank_175 x h
  have r10 := rank_181 x h
  have r11 := rank5_0877 x h
  have r12 := rank5_0894 x h
  linear_combination 2 * r0 + 3 * r1 + 1 * r2 + 4 * r3 + 2 * r4 + 1 * r5 + 14 * r6 + 4 * r7 + 3 * r8 + 3 * r9 + 1 * r10 + 1 * r11 + 1 * r12

theorem cut5_0337 (x : Coord) (h : Valid x) : (380235 : ℤ) ≤ (-276 : ℤ) * x 0 + (-188 : ℤ) * x 1 + (-124 : ℤ) * x 2 + (-38 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (-27 : ℤ) * x 9 + (-34 : ℤ) * x 21 + (46 : ℤ) * x 25 + (129 : ℤ) * x 26 + (214 : ℤ) * x 27 + (302 : ℤ) * x 28 := by
  have r0 := rank5_0107 x h
  have r1 := rank_097 x h
  have r2 := rank_133 x h
  have r3 := rank_157 x h
  have r4 := rank5_0762 x h
  have r5 := rank5_0850 x h
  have r6 := rank_171 x h
  linear_combination 2 * r0 + 10 * r1 + 19 * r2 + 3 * r3 + 3 * r4 + 2 * r5 + 5 * r6

theorem cut5_0338 (x : Coord) (h : Valid x) : (384367 : ℤ) ≤ (-295 : ℤ) * x 0 + (-207 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-38 : ℤ) * x 3 + (34 : ℤ) * x 7 + (-32 : ℤ) * x 9 + (-34 : ℤ) * x 21 + (46 : ℤ) * x 25 + (129 : ℤ) * x 26 + (214 : ℤ) * x 27 + (302 : ℤ) * x 28 := by
  have r0 := rank5_0107 x h
  have r1 := rank_097 x h
  have r2 := rank_136 x h
  have r3 := rank_157 x h
  have r4 := rank5_0762 x h
  have r5 := rank5_0850 x h
  have r6 := rank5_0863 x h
  linear_combination 2 * r0 + 10 * r1 + 19 * r2 + 3 * r3 + 3 * r4 + 2 * r5 + 5 * r6

theorem cut5_0339 (x : Coord) (h : Valid x) : (640199 : ℤ) ≤ (-473 : ℤ) * x 0 + (-329 : ℤ) * x 1 + (-185 : ℤ) * x 2 + (-66 : ℤ) * x 3 + (-60 : ℤ) * x 7 + (-35 : ℤ) * x 21 + (21 : ℤ) * x 22 + (69 : ℤ) * x 25 + (210 : ℤ) * x 26 + (354 : ℤ) * x 27 + (494 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_104 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0299 x h
  have r5 := rank5_0483 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  have r9 := rank_191 x h
  linear_combination 2 * r0 + 1 * r1 + 16 * r2 + 4 * r3 + 1 * r4 + 25 * r5 + 1 * r6 + 6 * r7 + 15 * r8 + 1 * r9


end LeapsInBounds.Proofs.Golomb586Case5Direct
