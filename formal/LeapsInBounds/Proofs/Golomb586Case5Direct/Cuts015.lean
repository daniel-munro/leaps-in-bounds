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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank113
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0300 (x : Coord) (h : Valid x) : (936667 : ℤ) ≤ (-713 : ℤ) * x 0 + (-507 : ℤ) * x 1 + (-301 : ℤ) * x 2 + (-95 : ℤ) * x 3 + (-39 : ℤ) * x 6 + (59 : ℤ) * x 7 + (-59 : ℤ) * x 21 + (134 : ℤ) * x 25 + (301 : ℤ) * x 26 + (507 : ℤ) * x 27 + (713 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0158 x h
  have r3 := rank5_0211 x h
  have r4 := rank_136 x h
  have r5 := rank_141 x h
  have r6 := rank_185 x h
  have r7 := rank_191 x h
  have r8 := rank5_0951 x h
  linear_combination 2 * r0 + 5 * r1 + 9 * r2 + 15 * r3 + 40 * r4 + 8 * r5 + 8 * r6 + 8 * r7 + 8 * r8

theorem cut5_0301 (x : Coord) (h : Valid x) : (703274 : ℤ) ≤ (-545 : ℤ) * x 0 + (-387 : ℤ) * x 1 + (-229 : ℤ) * x 2 + (-79 : ℤ) * x 3 + (-23 : ℤ) * x 6 + (51 : ℤ) * x 7 + (29 : ℤ) * x 21 + (86 : ℤ) * x 25 + (229 : ℤ) * x 26 + (355 : ℤ) * x 27 + (513 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0173 x h
  have r3 := rank5_0214 x h
  have r4 := rank_127 x h
  have r5 := rank_158 x h
  have r6 := rank_175 x h
  linear_combination 2 * r0 + 5 * r1 + 9 * r2 + 7 * r3 + 32 * r4 + 8 * r5 + 16 * r6

theorem cut5_0302 (x : Coord) (h : Valid x) : (923633 : ℤ) ≤ (-673 : ℤ) * x 0 + (-467 : ℤ) * x 1 + (-261 : ℤ) * x 2 + (-95 : ℤ) * x 3 + (-39 : ℤ) * x 6 + (-85 : ℤ) * x 7 + (5 : ℤ) * x 21 + (134 : ℤ) * x 25 + (301 : ℤ) * x 26 + (507 : ℤ) * x 27 + (673 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_102 x h
  have r3 := rank_111 x h
  have r4 := rank5_0458 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  linear_combination 2 * r0 + 5 * r1 + 9 * r2 + 15 * r3 + 40 * r4 + 8 * r5 + 24 * r6

theorem cut5_0303 (x : Coord) (h : Valid x) : (514006 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-173 : ℤ) * x 2 + (-67 : ℤ) * x 3 + (36 : ℤ) * x 7 + (24 : ℤ) * x 14 + (-30 : ℤ) * x 21 + (58 : ℤ) * x 25 + (166 : ℤ) * x 26 + (275 : ℤ) * x 27 + (391 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0147 x h
  have r2 := rank_097 x h
  have r3 := rank5_0417 x h
  have r4 := rank_136 x h
  have r5 := rank5_0703 x h
  have r6 := rank_160 x h
  have r7 := rank_176 x h
  linear_combination 2 * r0 + 9 * r1 + 5 * r2 + 7 * r3 + 18 * r4 + 1 * r5 + 7 * r6 + 9 * r7

theorem cut5_0304 (x : Coord) (h : Valid x) : (724089 : ℤ) ≤ (-538 : ℤ) * x 0 + (-376 : ℤ) * x 1 + (-235 : ℤ) * x 2 + (-73 : ℤ) * x 3 + (2 : ℤ) * x 7 + (-65 : ℤ) * x 16 + (-8 : ℤ) * x 21 + (102 : ℤ) * x 25 + (235 : ℤ) * x 26 + (397 : ℤ) * x 27 + (559 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0164 x h
  have r2 := rank5_0228 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0476 x h
  have r5 := rank5_0509 x h
  have r6 := rank5_0642 x h
  have r7 := rank_157 x h
  have r8 := rank5_0908 x h
  have r9 := rank5_0914 x h
  have r10 := rank5_0919 x h
  have r11 := rank_191 x h
  linear_combination 2 * r0 + 11 * r1 + 7 * r2 + 11 * r3 + 12 * r4 + 7 * r5 + 9 * r6 + 8 * r7 + 2 * r8 + 5 * r9 + 1 * r10 + 6 * r11

theorem cut5_0305 (x : Coord) (h : Valid x) : (706156 : ℤ) ≤ (-545 : ℤ) * x 0 + (-387 : ℤ) * x 1 + (-229 : ℤ) * x 2 + (-79 : ℤ) * x 3 + (-7 : ℤ) * x 6 + (51 : ℤ) * x 7 + (-51 : ℤ) * x 21 + (86 : ℤ) * x 25 + (229 : ℤ) * x 26 + (387 : ℤ) * x 27 + (545 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0210 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 2 * r0 + 14 * r1 + 7 * r2 + 32 * r3 + 8 * r4 + 16 * r5

theorem cut5_0306 (x : Coord) (h : Valid x) : (708585 : ℤ) ≤ (-545 : ℤ) * x 0 + (-387 : ℤ) * x 1 + (-229 : ℤ) * x 2 + (-79 : ℤ) * x 3 + (-14 : ℤ) * x 6 + (51 : ℤ) * x 7 + (-44 : ℤ) * x 21 + (86 : ℤ) * x 25 + (229 : ℤ) * x 26 + (387 : ℤ) * x 27 + (545 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0214 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  have r6 := rank_175 x h
  linear_combination 2 * r0 + 14 * r1 + 7 * r2 + 32 * r3 + 8 * r4 + 9 * r5 + 7 * r6

theorem cut5_0307 (x : Coord) (h : Valid x) : (506842 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-173 : ℤ) * x 2 + (-58 : ℤ) * x 3 + (36 : ℤ) * x 7 + (15 : ℤ) * x 14 + (6 : ℤ) * x 21 + (58 : ℤ) * x 25 + (166 : ℤ) * x 26 + (257 : ℤ) * x 27 + (373 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0417 x h
  have r3 := rank_127 x h
  have r4 := rank5_0703 x h
  have r5 := rank_160 x h
  have r6 := rank_173 x h
  linear_combination 2 * r0 + 14 * r1 + 7 * r2 + 18 * r3 + 1 * r4 + 7 * r5 + 9 * r6

theorem cut5_0308 (x : Coord) (h : Valid x) : (511705 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (-44 : ℤ) * x 21 + (65 : ℤ) * x 25 + (166 : ℤ) * x 26 + (282 : ℤ) * x 27 + (398 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_136 x h
  have r3 := rank_139 x h
  have r4 := rank_154 x h
  have r5 := rank_157 x h
  have r6 := rank_173 x h
  have r7 := rank_185 x h
  linear_combination 2 * r0 + 14 * r1 + 18 * r2 + 7 * r3 + 7 * r4 + 1 * r5 + 2 * r6 + 7 * r7

theorem cut5_0309 (x : Coord) (h : Valid x) : (508620 : ℤ) ≤ (-389 : ℤ) * x 0 + (-273 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-33 : ℤ) * x 9 + (-44 : ℤ) * x 21 + (58 : ℤ) * x 25 + (173 : ℤ) * x 26 + (282 : ℤ) * x 27 + (398 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_136 x h
  have r3 := rank_157 x h
  have r4 := rank5_0762 x h
  have r5 := rank_171 x h
  linear_combination 2 * r0 + 14 * r1 + 25 * r2 + 1 * r3 + 7 * r4 + 9 * r5

theorem cut5_0310 (x : Coord) (h : Valid x) : (618915 : ℤ) ≤ (-484 : ℤ) * x 0 + (-344 : ℤ) * x 1 + (-204 : ℤ) * x 2 + (-81 : ℤ) * x 3 + (37 : ℤ) * x 7 + (26 : ℤ) * x 13 + (11 : ℤ) * x 21 + (70 : ℤ) * x 25 + (204 : ℤ) * x 26 + (314 : ℤ) * x 27 + (451 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0235 x h
  have r3 := rank5_0271 x h
  have r4 := rank5_0422 x h
  have r5 := rank_127 x h
  have r6 := rank5_0574 x h
  have r7 := rank5_0605 x h
  have r8 := rank5_0702 x h
  have r9 := rank5_0763 x h
  have r10 := rank_174 x h
  have r11 := rank_176 x h
  have r12 := rank_181 x h
  linear_combination 2 * r0 + 15 * r1 + 3 * r2 + 3 * r3 + 8 * r4 + 16 * r5 + 1 * r6 + 3 * r7 + 6 * r8 + 2 * r9 + 4 * r10 + 3 * r11 + 4 * r12

theorem cut5_0311 (x : Coord) (h : Valid x) : (1531491 : ℤ) ≤ (-1158 : ℤ) * x 0 + (-857 : ℤ) * x 1 + (-511 : ℤ) * x 2 + (-165 : ℤ) * x 3 + (-61 : ℤ) * x 7 + (145 : ℤ) * x 12 + (54 : ℤ) * x 21 + (165 : ℤ) * x 25 + (511 : ℤ) * x 26 + (775 : ℤ) * x 27 + (1102 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0160 x h
  have r2 := rank5_0161 x h
  have r3 := rank5_0248 x h
  have r4 := rank_115 x h
  have r5 := rank_127 x h
  have r6 := rank5_0580 x h
  have r7 := rank_148 x h
  have r8 := rank5_0788 x h
  linear_combination 2 * r0 + 19 * r1 + 19 * r2 + 19 * r3 + 24 * r4 + 18 * r5 + 19 * r6 + 8 * r7 + 45 * r8

theorem cut5_0312 (x : Coord) (h : Valid x) : (2156534 : ℤ) ≤ (-1658 : ℤ) * x 0 + (-1182 : ℤ) * x 1 + (-706 : ℤ) * x 2 + (-284 : ℤ) * x 3 + (96 : ℤ) * x 7 + (77 : ℤ) * x 18 + (51 : ℤ) * x 21 + (230 : ℤ) * x 25 + (706 : ℤ) * x 26 + (1097 : ℤ) * x 27 + (1573 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_141 x h
  have r6 := rank_178 x h
  have r7 := rank_181 x h
  have r8 := rank5_0894 x h
  linear_combination 2 * r0 + 36 * r1 + 23 * r2 + 15 * r3 + 85 * r4 + 23 * r5 + 23 * r6 + 23 * r7 + 8 * r8

theorem cut5_0313 (x : Coord) (h : Valid x) : (2178889 : ℤ) ≤ (-1658 : ℤ) * x 0 + (-1182 : ℤ) * x 1 + (-706 : ℤ) * x 2 + (-284 : ℤ) * x 3 + (96 : ℤ) * x 7 + (77 : ℤ) * x 18 + (-119 : ℤ) * x 21 + (230 : ℤ) * x 25 + (706 : ℤ) * x 26 + (1182 : ℤ) * x 27 + (1658 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_141 x h
  have r6 := rank_178 x h
  have r7 := rank_181 x h
  have r8 := rank5_0894 x h
  linear_combination 2 * r0 + 36 * r1 + 23 * r2 + 15 * r3 + 85 * r4 + 23 * r5 + 23 * r6 + 23 * r7 + 8 * r8

theorem cut5_0314 (x : Coord) (h : Valid x) : (2156534 : ℤ) ≤ (-1573 : ℤ) * x 0 + (-1097 : ℤ) * x 1 + (-706 : ℤ) * x 2 + (-230 : ℤ) * x 3 + (-51 : ℤ) * x 7 + (-77 : ℤ) * x 10 + (-96 : ℤ) * x 21 + (284 : ℤ) * x 25 + (706 : ℤ) * x 26 + (1182 : ℤ) * x 27 + (1658 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_141 x h
  have r6 := rank_187 x h
  have r7 := rank_191 x h
  have r8 := rank5_0951 x h
  linear_combination 2 * r0 + 36 * r1 + 23 * r2 + 15 * r3 + 85 * r4 + 23 * r5 + 23 * r6 + 23 * r7 + 8 * r8

theorem cut5_0315 (x : Coord) (h : Valid x) : (2178889 : ℤ) ≤ (-1658 : ℤ) * x 0 + (-1182 : ℤ) * x 1 + (-706 : ℤ) * x 2 + (-230 : ℤ) * x 3 + (119 : ℤ) * x 7 + (-77 : ℤ) * x 10 + (-96 : ℤ) * x 21 + (284 : ℤ) * x 25 + (706 : ℤ) * x 26 + (1182 : ℤ) * x 27 + (1658 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_141 x h
  have r6 := rank_187 x h
  have r7 := rank_191 x h
  have r8 := rank5_0951 x h
  linear_combination 2 * r0 + 36 * r1 + 23 * r2 + 15 * r3 + 85 * r4 + 23 * r5 + 23 * r6 + 23 * r7 + 8 * r8

theorem cut5_0316 (x : Coord) (h : Valid x) : (1371632 : ℤ) ≤ (-1070 : ℤ) * x 0 + (-762 : ℤ) * x 1 + (-454 : ℤ) * x 2 + (-146 : ℤ) * x 3 + (20 : ℤ) * x 7 + (45 : ℤ) * x 9 + (91 : ℤ) * x 21 + (146 : ℤ) * x 25 + (417 : ℤ) * x 26 + (725 : ℤ) * x 27 + (988 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_167 x h
  linear_combination 2 * r0 + 38 * r1 + 24 * r2 + 37 * r3 + 8 * r4 + 45 * r5

theorem cut5_0317 (x : Coord) (h : Valid x) : (1372896 : ℤ) ≤ (-1070 : ℤ) * x 0 + (-762 : ℤ) * x 1 + (-454 : ℤ) * x 2 + (-154 : ℤ) * x 3 + (20 : ℤ) * x 7 + (53 : ℤ) * x 9 + (91 : ℤ) * x 21 + (146 : ℤ) * x 25 + (417 : ℤ) * x 26 + (725 : ℤ) * x 27 + (988 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_149 x h
  have r5 := rank_167 x h
  linear_combination 2 * r0 + 38 * r1 + 24 * r2 + 37 * r3 + 8 * r4 + 45 * r5

theorem cut5_0318 (x : Coord) (h : Valid x) : (1377706 : ℤ) ≤ (-1070 : ℤ) * x 0 + (-762 : ℤ) * x 1 + (-454 : ℤ) * x 2 + (-154 : ℤ) * x 3 + (20 : ℤ) * x 7 + (53 : ℤ) * x 9 + (54 : ℤ) * x 21 + (146 : ℤ) * x 25 + (454 : ℤ) * x 26 + (725 : ℤ) * x 27 + (988 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_149 x h
  have r5 := rank_167 x h
  linear_combination 2 * r0 + 38 * r1 + 24 * r2 + 37 * r3 + 8 * r4 + 45 * r5

theorem cut5_0319 (x : Coord) (h : Valid x) : (950825 : ℤ) ≤ (-711 : ℤ) * x 0 + (-495 : ℤ) * x 1 + (-279 : ℤ) * x 2 + (-94 : ℤ) * x 3 + (-83 : ℤ) * x 7 + (46 : ℤ) * x 21 + (-36 : ℤ) * x 22 + (136 : ℤ) * x 25 + (310 : ℤ) * x 26 + (495 : ℤ) * x 27 + (711 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_101 x h
  have r3 := rank_111 x h
  have r4 := rank_113 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  have r8 := rank5_0951 x h
  linear_combination 2 * r0 + 2 * r1 + 3 * r2 + 18 * r3 + 17 * r4 + 31 * r5 + 13 * r6 + 21 * r7 + 1 * r8


end LeapsInBounds.Proofs.Golomb586Case5Direct
