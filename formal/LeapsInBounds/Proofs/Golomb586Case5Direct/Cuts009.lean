/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0180 (x : Coord) (h : Valid x) : (169839 : ℤ) ≤ (-136 : ℤ) * x 0 + (-96 : ℤ) * x 1 + (-56 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (15 : ℤ) * x 6 + (-3 : ℤ) * x 7 + (10 : ℤ) * x 21 + (16 : ℤ) * x 25 + (54 : ℤ) * x 26 + (88 : ℤ) * x 27 + (125 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_101 x h
  have r2 := rank5_0238 x h
  have r3 := rank5_0246 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 6 * r2 + 3 * r3 + 2 * r4 + 4 * r5 + 2 * r6 + 1 * r7

theorem cut5_0181 (x : Coord) (h : Valid x) : (572819 : ℤ) ≤ (-444 : ℤ) * x 0 + (-316 : ℤ) * x 1 + (-188 : ℤ) * x 2 + (-60 : ℤ) * x 3 + (-25 : ℤ) * x 6 + (37 : ℤ) * x 7 + (54 : ℤ) * x 21 + (69 : ℤ) * x 25 + (163 : ℤ) * x 26 + (291 : ℤ) * x 27 + (419 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0158 x h
  have r3 := rank5_0173 x h
  have r4 := rank5_0214 x h
  have r5 := rank_121 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 6 * r3 + 9 * r4 + 25 * r5 + 1 * r6 + 4 * r7 + 15 * r8

theorem cut5_0182 (x : Coord) (h : Valid x) : (576069 : ℤ) ≤ (-444 : ℤ) * x 0 + (-316 : ℤ) * x 1 + (-188 : ℤ) * x 2 + (-60 : ℤ) * x 3 + (-25 : ℤ) * x 6 + (37 : ℤ) * x 7 + (29 : ℤ) * x 21 + (69 : ℤ) * x 25 + (188 : ℤ) * x 26 + (291 : ℤ) * x 27 + (419 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0158 x h
  have r3 := rank5_0173 x h
  have r4 := rank5_0214 x h
  have r5 := rank_127 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 6 * r3 + 9 * r4 + 25 * r5 + 1 * r6 + 4 * r7 + 15 * r8

theorem cut5_0183 (x : Coord) (h : Valid x) : (368179 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-45 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 11 + (18 : ℤ) * x 21 + (45 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank_177 x h
  have r7 := rank_192 x h
  linear_combination 1 * r0 + 2 * r1 + 8 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 1 * r6 + 8 * r7

theorem cut5_0184 (x : Coord) (h : Valid x) : (301075 : ℤ) ≤ (-234 : ℤ) * x 0 + (-166 : ℤ) * x 1 + (-98 : ℤ) * x 2 + (-32 : ℤ) * x 3 + (12 : ℤ) * x 7 + (-13 : ℤ) * x 18 + (26 : ℤ) * x 21 + (37 : ℤ) * x 25 + (88 : ℤ) * x 26 + (156 : ℤ) * x 27 + (224 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank5_0191 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_187 x h
  have r7 := rank_188 x h
  linear_combination 1 * r0 + 2 * r1 + 5 * r2 + 5 * r3 + 10 * r4 + 4 * r5 + 5 * r6 + 2 * r7

theorem cut5_0185 (x : Coord) (h : Valid x) : (250548 : ℤ) ≤ (-185 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-83 : ℤ) * x 2 + (-25 : ℤ) * x 3 + (-15 : ℤ) * x 7 + (16 : ℤ) * x 21 + (-22 : ℤ) * x 22 + (28 : ℤ) * x 25 + (83 : ℤ) * x 26 + (136 : ℤ) * x 27 + (194 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_111 x h
  have r2 := rank5_0266 x h
  have r3 := rank_113 x h
  have r4 := rank_148 x h
  have r5 := rank5_0796 x h
  have r6 := rank_180 x h
  have r7 := rank_191 x h
  linear_combination 1 * r0 + 2 * r1 + 9 * r2 + 6 * r3 + 4 * r4 + 5 * r5 + 1 * r6 + 1 * r7

theorem cut5_0186 (x : Coord) (h : Valid x) : (580586 : ℤ) ≤ (-429 : ℤ) * x 0 + (-299 : ℤ) * x 1 + (-191 : ℤ) * x 2 + (-61 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (-27 : ℤ) * x 10 + (25 : ℤ) * x 21 + (74 : ℤ) * x 25 + (191 : ℤ) * x 26 + (299 : ℤ) * x 27 + (429 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_124 x h
  have r5 := rank5_0592 x h
  have r6 := rank_146 x h
  have r7 := rank_187 x h
  have r8 := rank_194 x h
  linear_combination 1 * r0 + 3 * r1 + 13 * r2 + 9 * r3 + 12 * r4 + 10 * r5 + 4 * r6 + 9 * r7 + 4 * r8

theorem cut5_0187 (x : Coord) (h : Valid x) : (576991 : ℤ) ≤ (-444 : ℤ) * x 0 + (-316 : ℤ) * x 1 + (-188 : ℤ) * x 2 + (-60 : ℤ) * x 3 + (-27 : ℤ) * x 6 + (37 : ℤ) * x 7 + (29 : ℤ) * x 21 + (71 : ℤ) * x 25 + (188 : ℤ) * x 26 + (291 : ℤ) * x 27 + (419 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0173 x h
  have r3 := rank5_0214 x h
  have r4 := rank_127 x h
  have r5 := rank_142 x h
  have r6 := rank_146 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  have r9 := rank_194 x h
  linear_combination 1 * r0 + 3 * r1 + 6 * r2 + 9 * r3 + 25 * r4 + 1 * r5 + 2 * r6 + 2 * r7 + 13 * r8 + 2 * r9

theorem cut5_0188 (x : Coord) (h : Valid x) : (144605 : ℤ) ≤ (-115 : ℤ) * x 0 + (-81 : ℤ) * x 1 + (-47 : ℤ) * x 2 + (-13 : ℤ) * x 3 + (9 : ℤ) * x 7 + (-4 : ℤ) * x 24 + (16 : ℤ) * x 25 + (47 : ℤ) * x 26 + (77 : ℤ) * x 27 + (111 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_138 x h
  have r5 := rank_154 x h
  have r6 := rank_173 x h
  have r7 := rank_185 x h
  linear_combination 1 * r0 + 4 * r1 + 1 * r2 + 4 * r3 + 2 * r4 + 2 * r5 + 2 * r6 + 1 * r7

theorem cut5_0189 (x : Coord) (h : Valid x) : (1034033 : ℤ) ≤ (-794 : ℤ) * x 0 + (-566 : ℤ) * x 1 + (-338 : ℤ) * x 2 + (-110 : ℤ) * x 3 + (-47 : ℤ) * x 6 + (67 : ℤ) * x 7 + (51 : ℤ) * x 21 + (129 : ℤ) * x 25 + (338 : ℤ) * x 26 + (521 : ℤ) * x 27 + (749 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0173 x h
  have r3 := rank5_0214 x h
  have r4 := rank_127 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  have r8 := rank_187 x h
  linear_combination 1 * r0 + 5 * r1 + 12 * r2 + 15 * r3 + 45 * r4 + 5 * r5 + 4 * r6 + 23 * r7 + 4 * r8

theorem cut5_0190 (x : Coord) (h : Valid x) : (363235 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-10 : ℤ) * x 18 + (10 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_185 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0191 (x : Coord) (h : Valid x) : (360889 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-12 : ℤ) * x 17 + (34 : ℤ) * x 21 + (38 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank5_0639 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_196 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 1 * r4 + 3 * r5 + 8 * r6 + 1 * r7

theorem cut5_0192 (x : Coord) (h : Valid x) : (362709 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-12 : ℤ) * x 17 + (20 : ℤ) * x 21 + (38 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0639 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_196 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 1 * r4 + 3 * r5 + 8 * r6 + 1 * r7

theorem cut5_0193 (x : Coord) (h : Valid x) : (363891 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-18 : ℤ) * x 17 + (20 : ℤ) * x 21 + (44 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0639 x h
  have r5 := rank_173 x h
  have r6 := rank_185 x h
  have r7 := rank_196 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 2 * r5 + 3 * r6 + 4 * r7

theorem cut5_0194 (x : Coord) (h : Valid x) : (95813 : ℤ) ≤ (-75 : ℤ) * x 0 + (-53 : ℤ) * x 1 + (-31 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (9 : ℤ) * x 7 + (-5 : ℤ) * x 8 + (2 : ℤ) * x 21 + (12 : ℤ) * x 25 + (31 : ℤ) * x 26 + (49 : ℤ) * x 27 + (71 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0156 x h
  have r2 := rank_127 x h
  have r3 := rank5_0541 x h
  have r4 := rank5_0718 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 2 * r1 + 4 * r2 + 1 * r3 + 1 * r4 + 2 * r5

theorem cut5_0195 (x : Coord) (h : Valid x) : (326028 : ℤ) ≤ (-244 : ℤ) * x 0 + (-170 : ℤ) * x 1 + (-96 : ℤ) * x 2 + (-32 : ℤ) * x 3 + (-30 : ℤ) * x 7 + (17 : ℤ) * x 21 + (-4 : ℤ) * x 23 + (39 : ℤ) * x 25 + (106 : ℤ) * x 26 + (170 : ℤ) * x 27 + (244 : ℤ) * x 28 := by
  have r0 := rank5_0096 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0369 x h
  have r6 := rank_123 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  have r9 := rank_191 x h
  have r10 := rank5_1048 x h
  linear_combination 1 * r0 + 2 * r1 + 2 * r2 + 5 * r3 + 4 * r4 + 1 * r5 + 10 * r6 + 4 * r7 + 2 * r8 + 5 * r9 + 1 * r10

theorem cut5_0196 (x : Coord) (h : Valid x) : (96224 : ℤ) ≤ (-75 : ℤ) * x 0 + (-53 : ℤ) * x 1 + (-31 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (9 : ℤ) * x 7 + (-6 : ℤ) * x 8 + (2 : ℤ) * x 21 + (13 : ℤ) * x 25 + (31 : ℤ) * x 26 + (49 : ℤ) * x 27 + (71 : ℤ) * x 28 := by
  have r0 := rank5_0097 x h
  have r1 := rank5_0156 x h
  have r2 := rank_127 x h
  have r3 := rank5_0541 x h
  have r4 := rank5_0718 x h
  have r5 := rank_173 x h
  have r6 := rank_189 x h
  linear_combination 1 * r0 + 2 * r1 + 4 * r2 + 1 * r3 + 1 * r4 + 1 * r5 + 1 * r6

theorem cut5_0197 (x : Coord) (h : Valid x) : (2931588 : ℤ) ≤ (-2165 : ℤ) * x 0 + (-1520 : ℤ) * x 1 + (-971 : ℤ) * x 2 + (-326 : ℤ) * x 3 + (-168 : ℤ) * x 7 + (321 : ℤ) * x 21 + (-114 : ℤ) * x 23 + (326 : ℤ) * x 25 + (945 : ℤ) * x 26 + (1507 : ℤ) * x 27 + (2165 : ℤ) * x 28 := by
  have r0 := rank5_0098 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0339 x h
  have r5 := rank5_0396 x h
  have r6 := rank_120 x h
  have r7 := rank5_0750 x h
  have r8 := rank5_0777 x h
  have r9 := rank_180 x h
  have r10 := rank5_0978 x h
  have r11 := rank5_0979 x h
  have r12 := rank5_1048 x h
  linear_combination 1 * r0 + 69 * r1 + 13 * r2 + 91 * r3 + 4 * r4 + 13 * r5 + 13 * r6 + 8 * r7 + 96 * r8 + 13 * r9 + 3 * r10 + 1 * r11 + 4 * r12

theorem cut5_0198 (x : Coord) (h : Valid x) : (7350817 : ℤ) ≤ (-5437 : ℤ) * x 0 + (-3787 : ℤ) * x 1 + (-2399 : ℤ) * x 2 + (-813 : ℤ) * x 3 + (-461 : ℤ) * x 7 + (767 : ℤ) * x 21 + (-435 : ℤ) * x 23 + (830 : ℤ) * x 25 + (2463 : ℤ) * x 26 + (3811 : ℤ) * x 27 + (5461 : ℤ) * x 28 := by
  have r0 := rank5_0098 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0336 x h
  have r6 := rank5_0371 x h
  have r7 := rank5_0568 x h
  have r8 := rank5_0629 x h
  have r9 := rank5_0771 x h
  have r10 := rank5_0776 x h
  have r11 := rank5_0777 x h
  have r12 := rank_191 x h
  have r13 := rank_194 x h
  have r14 := rank5_0978 x h
  have r15 := rank5_0979 x h
  have r16 := rank5_1048 x h
  linear_combination 1 * r0 + 90 * r1 + 79 * r2 + 37 * r3 + 263 * r4 + 4 * r5 + 4 * r6 + 5 * r7 + 24 * r8 + 30 * r9 + 5 * r10 + 262 * r11 + 4 * r12 + 4 * r13 + 3 * r14 + 1 * r15 + 9 * r16

theorem cut5_0199 (x : Coord) (h : Valid x) : (96106 : ℤ) ≤ (-75 : ℤ) * x 0 + (-53 : ℤ) * x 1 + (-31 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (9 : ℤ) * x 7 + (-6 : ℤ) * x 8 + (3 : ℤ) * x 21 + (12 : ℤ) * x 25 + (31 : ℤ) * x 26 + (49 : ℤ) * x 27 + (71 : ℤ) * x 28 := by
  have r0 := rank5_0099 x h
  have r1 := rank5_0156 x h
  have r2 := rank_127 x h
  have r3 := rank5_0541 x h
  have r4 := rank5_0718 x h
  have r5 := rank_173 x h
  have r6 := rank_177 x h
  linear_combination 1 * r0 + 2 * r1 + 4 * r2 + 1 * r3 + 1 * r4 + 1 * r5 + 1 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
