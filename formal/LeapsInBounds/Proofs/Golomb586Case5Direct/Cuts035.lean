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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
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

theorem cut5_0700 (x : Coord) (h : Valid x) : (1071180 : ℤ) ≤ (-839 : ℤ) * x 0 + (-595 : ℤ) * x 1 + (-351 : ℤ) * x 2 + (-122 : ℤ) * x 3 + (77 : ℤ) * x 7 + (64 : ℤ) * x 19 + (-82 : ℤ) * x 21 + (107 : ℤ) * x 25 + (351 : ℤ) * x 26 + (573 : ℤ) * x 27 + (817 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank5_0772 x h
  have r6 := rank_165 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0701 (x : Coord) (h : Valid x) : (1077113 : ℤ) ≤ (-839 : ℤ) * x 0 + (-595 : ℤ) * x 1 + (-351 : ℤ) * x 2 + (-122 : ℤ) * x 3 + (77 : ℤ) * x 7 + (30 : ℤ) * x 19 + (-82 : ℤ) * x 21 + (107 : ℤ) * x 25 + (351 : ℤ) * x 26 + (590 : ℤ) * x 27 + (834 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank5_0772 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0702 (x : Coord) (h : Valid x) : (1265544 : ℤ) ≤ (-955 : ℤ) * x 0 + (-663 : ℤ) * x 1 + (-371 : ℤ) * x 2 + (-131 : ℤ) * x 3 + (-85 : ℤ) * x 7 + (72 : ℤ) * x 19 + (-76 : ℤ) * x 21 + (131 : ℤ) * x 25 + (418 : ℤ) * x 26 + (684 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_148 x h
  have r5 := rank5_0747 x h
  have r6 := rank_165 x h
  linear_combination 5 * r0 + 34 * r1 + 9 * r2 + 52 * r3 + 15 * r4 + 5 * r5 + 26 * r6

theorem cut5_0703 (x : Coord) (h : Valid x) : (1537542 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (5 : ℤ) * x 5 + (98 : ℤ) * x 7 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0704 (x : Coord) (h : Valid x) : (1538305 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (5 : ℤ) * x 5 + (98 : ℤ) * x 7 + (-110 : ℤ) * x 21 + (180 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank5_0348 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0705 (x : Coord) (h : Valid x) : (765687 : ℤ) ≤ (-599 : ℤ) * x 0 + (-425 : ℤ) * x 1 + (-251 : ℤ) * x 2 + (-92 : ℤ) * x 3 + (52 : ℤ) * x 7 + (11 : ℤ) * x 21 + (28 : ℤ) * x 23 + (87 : ℤ) * x 25 + (251 : ℤ) * x 26 + (391 : ℤ) * x 27 + (547 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0129 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 18 * r1 + 3 * r2 + 34 * r3 + 10 * r4 + 17 * r5

theorem cut5_0706 (x : Coord) (h : Valid x) : (902619 : ℤ) ≤ (-711 : ℤ) * x 0 + (-505 : ℤ) * x 1 + (-299 : ℤ) * x 2 + (-98 : ℤ) * x 3 + (48 : ℤ) * x 7 + (55 : ℤ) * x 21 + (54 : ℤ) * x 23 + (93 : ℤ) * x 25 + (263 : ℤ) * x 26 + (447 : ℤ) * x 27 + (653 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0126 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 22 * r1 + 7 * r2 + 36 * r3 + 10 * r4 + 23 * r5

theorem cut5_0707 (x : Coord) (h : Valid x) : (904423 : ℤ) ≤ (-711 : ℤ) * x 0 + (-505 : ℤ) * x 1 + (-299 : ℤ) * x 2 + (-98 : ℤ) * x 3 + (48 : ℤ) * x 7 + (55 : ℤ) * x 21 + (32 : ℤ) * x 23 + (93 : ℤ) * x 25 + (263 : ℤ) * x 26 + (469 : ℤ) * x 27 + (653 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0129 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 22 * r1 + 7 * r2 + 36 * r3 + 10 * r4 + 23 * r5

theorem cut5_0708 (x : Coord) (h : Valid x) : (1503243 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-178 : ℤ) * x 3 + (43 : ℤ) * x 5 + (98 : ℤ) * x 7 + (29 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1092 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_158 x h
  have r5 := rank5_0820 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0709 (x : Coord) (h : Valid x) : (1522087 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (129 : ℤ) * x 7 + (-60 : ℤ) * x 14 + (56 : ℤ) * x 21 + (180 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0150 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_112 x h
  have r5 := rank_127 x h
  have r6 := rank5_0712 x h
  have r7 := rank5_0860 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 7 * r1 + 28 * r2 + 7 * r3 + 7 * r4 + 66 * r5 + 20 * r6 + 26 * r7 + 7 * r8

theorem cut5_0710 (x : Coord) (h : Valid x) : (1293867 : ℤ) ≤ (-940 : ℤ) * x 0 + (-650 : ℤ) * x 1 + (-415 : ℤ) * x 2 + (-125 : ℤ) * x 3 + (-57 : ℤ) * x 6 + (-54 : ℤ) * x 7 + (-56 : ℤ) * x 21 + (182 : ℤ) * x 25 + (415 : ℤ) * x 26 + (705 : ℤ) * x 27 + (995 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0158 x h
  have r3 := rank_111 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  have r7 := rank5_0951 x h
  linear_combination 5 * r0 + 8 * r1 + 9 * r2 + 24 * r3 + 55 * r4 + 11 * r5 + 24 * r6 + 9 * r7

theorem cut5_0711 (x : Coord) (h : Valid x) : (1534890 : ℤ) ≤ (-1125 : ℤ) * x 0 + (-779 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-62 : ℤ) * x 7 + (-103 : ℤ) * x 21 + (206 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_158 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 9 * r1 + 33 * r2 + 7 * r3 + 66 * r4 + 20 * r5 + 33 * r6

theorem cut5_0712 (x : Coord) (h : Valid x) : (1546407 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (70 : ℤ) * x 7 + (33 : ℤ) * x 18 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_177 x h
  linear_combination 5 * r0 + 9 * r1 + 33 * r2 + 7 * r3 + 66 * r4 + 20 * r5 + 33 * r6

theorem cut5_0713 (x : Coord) (h : Valid x) : (1529510 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-206 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-20 : ℤ) * x 14 + (148 : ℤ) * x 21 + (173 : ℤ) * x 25 + (433 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank5_0712 x h
  have r6 := rank_176 x h
  linear_combination 5 * r0 + 9 * r1 + 33 * r2 + 7 * r3 + 66 * r4 + 20 * r5 + 33 * r6

theorem cut5_0714 (x : Coord) (h : Valid x) : (1301412 : ℤ) ≤ (-995 : ℤ) * x 0 + (-705 : ℤ) * x 1 + (-415 : ℤ) * x 2 + (-125 : ℤ) * x 3 + (-65 : ℤ) * x 6 + (80 : ℤ) * x 7 + (-56 : ℤ) * x 21 + (166 : ℤ) * x 25 + (415 : ℤ) * x 26 + (705 : ℤ) * x 27 + (995 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0214 x h
  have r3 := rank_136 x h
  have r4 := rank_146 x h
  have r5 := rank_148 x h
  have r6 := rank_175 x h
  have r7 := rank_194 x h
  have r8 := rank5_0951 x h
  linear_combination 5 * r0 + 17 * r1 + 24 * r2 + 55 * r3 + 8 * r4 + 3 * r5 + 16 * r6 + 8 * r7 + 9 * r8

theorem cut5_0715 (x : Coord) (h : Valid x) : (1661274 : ℤ) ≤ (-1236 : ℤ) * x 0 + (-864 : ℤ) * x 1 + (-538 : ℤ) * x 2 + (-166 : ℤ) * x 3 + (11 : ℤ) * x 7 + (-148 : ℤ) * x 16 + (-44 : ℤ) * x 21 + (255 : ℤ) * x 25 + (538 : ℤ) * x 26 + (910 : ℤ) * x 27 + (1282 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0164 x h
  have r2 := rank5_0212 x h
  have r3 := rank5_0228 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0476 x h
  have r6 := rank5_0509 x h
  have r7 := rank5_0536 x h
  have r8 := rank5_0642 x h
  have r9 := rank_157 x h
  have r10 := rank5_0914 x h
  have r11 := rank_191 x h
  linear_combination 5 * r0 + 22 * r1 + 7 * r2 + 13 * r3 + 20 * r4 + 33 * r5 + 4 * r6 + 16 * r7 + 13 * r8 + 20 * r9 + 20 * r10 + 13 * r11

theorem cut5_0716 (x : Coord) (h : Valid x) : (1518803 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-53 : ℤ) * x 16 + (49 : ℤ) * x 21 + (186 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0435 x h
  have r5 := rank_127 x h
  have r6 := rank5_0698 x h
  have r7 := rank_157 x h
  have r8 := rank5_0859 x h
  have r9 := rank_191 x h
  linear_combination 5 * r0 + 29 * r1 + 13 * r2 + 7 * r3 + 13 * r4 + 53 * r5 + 13 * r6 + 7 * r7 + 20 * r8 + 13 * r9

theorem cut5_0717 (x : Coord) (h : Valid x) : (1551159 : ℤ) ≤ (-1171 : ℤ) * x 0 + (-825 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (63 : ℤ) * x 7 + (-119 : ℤ) * x 14 + (-83 : ℤ) * x 21 + (252 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0150 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0481 x h
  have r5 := rank5_0531 x h
  have r6 := rank_161 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 33 * r1 + 9 * r2 + 7 * r3 + 20 * r4 + 46 * r5 + 20 * r6 + 33 * r7

theorem cut5_0718 (x : Coord) (h : Valid x) : (1544097 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-73 : ℤ) * x 14 + (-83 : ℤ) * x 21 + (206 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0150 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0482 x h
  have r5 := rank_136 x h
  have r6 := rank_161 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 33 * r1 + 9 * r2 + 7 * r3 + 20 * r4 + 46 * r5 + 20 * r6 + 33 * r7

theorem cut5_0719 (x : Coord) (h : Valid x) : (1549937 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-53 : ℤ) * x 14 + (-83 : ℤ) * x 21 + (206 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0150 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank5_0712 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 33 * r1 + 9 * r2 + 7 * r3 + 66 * r4 + 20 * r5 + 33 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
