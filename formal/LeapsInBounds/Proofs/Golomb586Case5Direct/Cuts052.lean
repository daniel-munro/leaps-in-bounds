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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank128
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank129
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1040 (x : Coord) (h : Valid x) : (2332547 : ℤ) ≤ (-1823 : ℤ) * x 0 + (-1293 : ℤ) * x 1 + (-763 : ℤ) * x 2 + (-241 : ℤ) * x 3 + (81 : ℤ) * x 7 + (200 : ℤ) * x 21 + (-45 : ℤ) * x 22 + (233 : ℤ) * x 25 + (687 : ℤ) * x 26 + (1217 : ℤ) * x 27 + (1747 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank5_0173 x h
  have r3 := rank_102 x h
  have r4 := rank_113 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_173 x h
  have r8 := rank_175 x h
  have r9 := rank_181 x h
  linear_combination 8 * r0 + 8 * r1 + 37 * r2 + 8 * r3 + 42 * r4 + 76 * r5 + 32 * r6 + 1 * r7 + 45 * r8 + 8 * r9

theorem cut5_1041 (x : Coord) (h : Valid x) : (2203865 : ℤ) ≤ (-1725 : ℤ) * x 0 + (-1223 : ℤ) * x 1 + (-721 : ℤ) * x 2 + (-219 : ℤ) * x 3 + (75 : ℤ) * x 7 + (184 : ℤ) * x 21 + (-55 : ℤ) * x 22 + (219 : ℤ) * x 25 + (653 : ℤ) * x 26 + (1155 : ℤ) * x 27 + (1657 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0173 x h
  have r2 := rank_113 x h
  have r3 := rank5_0269 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_175 x h
  have r8 := rank_180 x h
  linear_combination 8 * r0 + 47 * r1 + 38 * r2 + 8 * r3 + 68 * r4 + 32 * r5 + 3 * r6 + 39 * r7 + 8 * r8

theorem cut5_1042 (x : Coord) (h : Valid x) : (2216747 : ℤ) ≤ (-1725 : ℤ) * x 0 + (-1223 : ℤ) * x 1 + (-721 : ℤ) * x 2 + (-219 : ℤ) * x 3 + (75 : ℤ) * x 7 + (116 : ℤ) * x 21 + (-102 : ℤ) * x 22 + (266 : ℤ) * x 25 + (721 : ℤ) * x 26 + (1155 : ℤ) * x 27 + (1657 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0214 x h
  have r2 := rank_113 x h
  have r3 := rank5_0269 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_175 x h
  have r8 := rank_180 x h
  linear_combination 8 * r0 + 47 * r1 + 38 * r2 + 8 * r3 + 68 * r4 + 32 * r5 + 3 * r6 + 39 * r7 + 8 * r8

theorem cut5_1043 (x : Coord) (h : Valid x) : (3176272 : ℤ) ≤ (-2280 : ℤ) * x 0 + (-1661 : ℤ) * x 1 + (-1036 : ℤ) * x 2 + (-333 : ℤ) * x 3 + (-280 : ℤ) * x 6 + (-20 : ℤ) * x 7 + (347 : ℤ) * x 21 + (374 : ℤ) * x 25 + (943 : ℤ) * x 26 + (1617 : ℤ) * x 27 + (2329 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0173 x h
  have r2 := rank5_0268 x h
  have r3 := rank_120 x h
  have r4 := rank5_0678 x h
  have r5 := rank5_0799 x h
  have r6 := rank_180 x h
  have r7 := rank_191 x h
  have r8 := rank5_0940 x h
  have r9 := rank5_0980 x h
  linear_combination 8 * r0 + 87 * r1 + 49 * r2 + 93 * r3 + 23 * r4 + 38 * r5 + 8 * r6 + 27 * r7 + 14 * r8 + 9 * r9

theorem cut5_1044 (x : Coord) (h : Valid x) : (587882 : ℤ) ≤ (-428 : ℤ) * x 0 + (-294 : ℤ) * x 1 + (-177 : ℤ) * x 2 + (-54 : ℤ) * x 3 + (-61 : ℤ) * x 5 + (-7 : ℤ) * x 7 + (-11 : ℤ) * x 21 + (80 : ℤ) * x 25 + (196 : ℤ) * x 26 + (311 : ℤ) * x 27 + (445 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0121 x h
  have r2 := rank_114 x h
  have r3 := rank_133 x h
  have r4 := rank_148 x h
  have r5 := rank5_0771 x h
  have r6 := rank5_0951 x h
  linear_combination 8 * r0 + 8 * r1 + 10 * r2 + 17 * r3 + 3 * r4 + 11 * r5 + 10 * r6

theorem cut5_1045 (x : Coord) (h : Valid x) : (592372 : ℤ) ≤ (-445 : ℤ) * x 0 + (-311 : ℤ) * x 1 + (-187 : ℤ) * x 2 + (-54 : ℤ) * x 3 + (-61 : ℤ) * x 5 + (27 : ℤ) * x 7 + (33 : ℤ) * x 21 + (80 : ℤ) * x 25 + (196 : ℤ) * x 26 + (294 : ℤ) * x 27 + (428 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0121 x h
  have r2 := rank5_0287 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank5_0771 x h
  have r6 := rank5_0777 x h
  have r7 := rank5_0951 x h
  linear_combination 8 * r0 + 8 * r1 + 10 * r2 + 17 * r3 + 3 * r4 + 1 * r5 + 10 * r6 + 10 * r7

theorem cut5_1046 (x : Coord) (h : Valid x) : (5981371 : ℤ) ≤ (-4704 : ℤ) * x 0 + (-3334 : ℤ) * x 1 + (-1964 : ℤ) * x 2 + (-621 : ℤ) * x 3 + (270 : ℤ) * x 7 + (534 : ℤ) * x 21 + (-138 : ℤ) * x 23 + (621 : ℤ) * x 25 + (1742 : ℤ) * x 26 + (3112 : ℤ) * x 27 + (4482 : ℤ) * x 28 := by
  have r0 := rank5_0098 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank5_0287 x h
  have r5 := rank5_0333 x h
  have r6 := rank_121 x h
  have r7 := rank_148 x h
  have r8 := rank5_0840 x h
  have r9 := rank_175 x h
  have r10 := rank_181 x h
  have r11 := rank5_0877 x h
  have r12 := rank5_0952 x h
  linear_combination 8 * r0 + 4 * r1 + 116 * r2 + 63 * r3 + 55 * r4 + 4 * r5 + 222 * r6 + 68 * r7 + 59 * r8 + 59 * r9 + 4 * r10 + 4 * r11 + 19 * r12

theorem cut5_1047 (x : Coord) (h : Valid x) : (1643725 : ℤ) ≤ (-1190 : ℤ) * x 0 + (-828 : ℤ) * x 1 + (-466 : ℤ) * x 2 + (-176 : ℤ) * x 3 + (-141 : ℤ) * x 7 + (-70 : ℤ) * x 8 + (-61 : ℤ) * x 21 + (217 : ℤ) * x 25 + (543 : ℤ) * x 26 + (905 : ℤ) * x 27 + (1267 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank5_0194 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank5_0632 x h
  have r6 := rank5_0648 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  have r9 := rank5_1055 x h
  linear_combination 8 * r0 + 31 * r1 + 5 * r2 + 19 * r3 + 57 * r4 + 5 * r5 + 15 * r6 + 31 * r7 + 5 * r8 + 5 * r9

theorem cut5_1048 (x : Coord) (h : Valid x) : (1021233 : ℤ) ≤ (-764 : ℤ) * x 0 + (-543 : ℤ) * x 1 + (-315 : ℤ) * x 2 + (-114 : ℤ) * x 3 + (-79 : ℤ) * x 7 + (40 : ℤ) * x 16 + (89 : ℤ) * x 21 + (114 : ℤ) * x 25 + (308 : ℤ) * x 26 + (520 : ℤ) * x 27 + (744 : ℤ) * x 28 := by
  have r0 := rank5_0025 x h
  have r1 := rank_101 x h
  have r2 := rank_102 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank_115 x h
  have r6 := rank_120 x h
  have r7 := rank5_0739 x h
  have r8 := rank_165 x h
  have r9 := rank5_0806 x h
  have r10 := rank5_0831 x h
  have r11 := rank5_1029 x h
  linear_combination 9 * r0 + 16 * r1 + 1 * r2 + 1 * r3 + 30 * r4 + 4 * r5 + 7 * r6 + 27 * r7 + 2 * r8 + 10 * r9 + 3 * r10 + 4 * r11

theorem cut5_1049 (x : Coord) (h : Valid x) : (3432793 : ℤ) ≤ (-2572 : ℤ) * x 0 + (-1794 : ℤ) * x 1 + (-1016 : ℤ) * x 2 + (-341 : ℤ) * x 3 + (-391 : ℤ) * x 7 + (171 : ℤ) * x 14 + (104 : ℤ) * x 21 + (342 : ℤ) * x 25 + (1119 : ℤ) * x 26 + (1801 : ℤ) * x 27 + (2577 : ℤ) * x 28 := by
  have r0 := rank5_0030 x h
  have r1 := rank5_0063 x h
  have r2 := rank5_0133 x h
  have r3 := rank5_0148 x h
  have r4 := rank_098 x h
  have r5 := rank5_0242 x h
  have r6 := rank5_0256 x h
  have r7 := rank_113 x h
  have r8 := rank_115 x h
  have r9 := rank5_0415 x h
  have r10 := rank_123 x h
  have r11 := rank5_0489 x h
  have r12 := rank_150 x h
  have r13 := rank_169 x h
  have r14 := rank_180 x h
  have r15 := rank5_0963 x h
  have r16 := rank5_1055 x h
  linear_combination 9 * r0 + 7 * r1 + 7 * r2 + 74 * r3 + 8 * r4 + 1 * r5 + 17 * r6 + 8 * r7 + 25 * r8 + 1 * r9 + 95 * r10 + 7 * r11 + 47 * r12 + 1 * r13 + 65 * r14 + 1 * r15 + 16 * r16

theorem cut5_1050 (x : Coord) (h : Valid x) : (2386041 : ℤ) ≤ (-1846 : ℤ) * x 0 + (-1310 : ℤ) * x 1 + (-774 : ℤ) * x 2 + (-238 : ℤ) * x 3 + (73 : ℤ) * x 7 + (-120 : ℤ) * x 14 + (256 : ℤ) * x 21 + (259 : ℤ) * x 25 + (698 : ℤ) * x 26 + (1233 : ℤ) * x 27 + (1769 : ℤ) * x 28 := by
  have r0 := rank5_0036 x h
  have r1 := rank5_0051 x h
  have r2 := rank5_0149 x h
  have r3 := rank5_0150 x h
  have r4 := rank5_0169 x h
  have r5 := rank_100 x h
  have r6 := rank_112 x h
  have r7 := rank5_0285 x h
  have r8 := rank_121 x h
  have r9 := rank5_0448 x h
  have r10 := rank5_0677 x h
  have r11 := rank_180 x h
  have r12 := rank_191 x h
  have r13 := rank5_1055 x h
  linear_combination 9 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 54 * r4 + 4 * r5 + 22 * r6 + 9 * r7 + 76 * r8 + 1 * r9 + 30 * r10 + 28 * r11 + 21 * r12 + 9 * r13

theorem cut5_1051 (x : Coord) (h : Valid x) : (10733156 : ℤ) ≤ (-8060 : ℤ) * x 0 + (-5688 : ℤ) * x 1 + (-3316 : ℤ) * x 2 + (-1159 : ℤ) * x 3 + (-1186 : ℤ) * x 7 + (792 : ℤ) * x 12 + (785 : ℤ) * x 21 + (1159 : ℤ) * x 25 + (3316 : ℤ) * x 26 + (5539 : ℤ) * x 27 + (7818 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank5_0194 x h
  have r3 := rank_115 x h
  have r4 := rank5_0289 x h
  have r5 := rank5_0593 x h
  have r6 := rank_148 x h
  have r7 := rank5_0754 x h
  have r8 := rank5_0806 x h
  have r9 := rank5_0831 x h
  have r10 := rank5_1055 x h
  linear_combination 9 * r0 + 72 * r1 + 176 * r2 + 401 * r3 + 22 * r4 + 88 * r5 + 27 * r6 + 215 * r7 + 61 * r8 + 93 * r9 + 22 * r10

theorem cut5_1052 (x : Coord) (h : Valid x) : (868532 : ℤ) ≤ (-642 : ℤ) * x 0 + (-446 : ℤ) * x 1 + (-269 : ℤ) * x 2 + (-95 : ℤ) * x 3 + (-85 : ℤ) * x 7 + (67 : ℤ) * x 16 + (-38 : ℤ) * x 21 + (95 : ℤ) * x 25 + (291 : ℤ) * x 26 + (463 : ℤ) * x 27 + (659 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0467 x h
  have r5 := rank5_0673 x h
  have r6 := rank5_0766 x h
  have r7 := rank5_0774 x h
  have r8 := rank5_0775 x h
  have r9 := rank5_0843 x h
  linear_combination 9 * r0 + 5 * r1 + 9 * r2 + 17 * r3 + 22 * r4 + 3 * r5 + 7 * r6 + 12 * r7 + 5 * r8 + 9 * r9

theorem cut5_1053 (x : Coord) (h : Valid x) : (1457253 : ℤ) ≤ (-1081 : ℤ) * x 0 + (-751 : ℤ) * x 1 + (-421 : ℤ) * x 2 + (-149 : ℤ) * x 3 + (-133 : ℤ) * x 7 + (29 : ℤ) * x 16 + (-87 : ℤ) * x 21 + (166 : ℤ) * x 25 + (479 : ℤ) * x 26 + (809 : ℤ) * x 27 + (1139 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank5_0838 x h
  have r7 := rank5_0843 x h
  have r8 := rank_189 x h
  linear_combination 9 * r0 + 8 * r1 + 26 * r2 + 11 * r3 + 58 * r4 + 16 * r5 + 11 * r6 + 9 * r7 + 17 * r8

theorem cut5_1054 (x : Coord) (h : Valid x) : (413498 : ℤ) ≤ (-323 : ℤ) * x 0 + (-229 : ℤ) * x 1 + (-135 : ℤ) * x 2 + (-55 : ℤ) * x 3 + (32 : ℤ) * x 7 + (-3 : ℤ) * x 21 + (34 : ℤ) * x 23 + (46 : ℤ) * x 25 + (135 : ℤ) * x 26 + (207 : ℤ) * x 27 + (291 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0125 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0601 x h
  have r5 := rank_158 x h
  have r6 := rank5_0820 x h
  linear_combination 9 * r0 + 2 * r1 + 1 * r2 + 19 * r3 + 1 * r4 + 5 * r5 + 10 * r6

theorem cut5_1055 (x : Coord) (h : Valid x) : (912874 : ℤ) ≤ (-727 : ℤ) * x 0 + (-509 : ℤ) * x 1 + (-291 : ℤ) * x 2 + (-78 : ℤ) * x 3 + (57 : ℤ) * x 7 + (-47 : ℤ) * x 21 + (-36 : ℤ) * x 24 + (104 : ℤ) * x 25 + (291 : ℤ) * x 26 + (509 : ℤ) * x 27 + (727 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0172 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank_154 x h
  have r7 := rank_185 x h
  have r8 := rank5_0921 x h
  linear_combination 9 * r0 + 20 * r1 + 5 * r2 + 8 * r3 + 23 * r4 + 13 * r5 + 13 * r6 + 13 * r7 + 5 * r8

theorem cut5_1056 (x : Coord) (h : Valid x) : (7353226 : ℤ) ≤ (-5412 : ℤ) * x 0 + (-3766 : ℤ) * x 1 + (-2406 : ℤ) * x 2 + (-760 : ℤ) * x 3 + (-386 : ℤ) * x 7 + (-396 : ℤ) * x 21 + (313 : ℤ) * x 22 + (770 : ℤ) * x 25 + (2406 : ℤ) * x 26 + (3996 : ℤ) * x 27 + (5641 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank5_0182 x h
  have r3 := rank_104 x h
  have r4 := rank5_0238 x h
  have r5 := rank5_0250 x h
  have r6 := rank_133 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  have r10 := rank_191 x h
  linear_combination 9 * r0 + 9 * r1 + 16 * r2 + 183 * r3 + 56 * r4 + 1 * r5 + 286 * r6 + 17 * r7 + 63 * r8 + 182 * r9 + 1 * r10

theorem cut5_1057 (x : Coord) (h : Valid x) : (2833261 : ℤ) ≤ (-2159 : ℤ) * x 0 + (-1525 : ℤ) * x 1 + (-915 : ℤ) * x 2 + (-286 : ℤ) * x 3 + (-185 : ℤ) * x 6 + (144 : ℤ) * x 7 + (179 : ℤ) * x 21 + (314 : ℤ) * x 25 + (915 : ℤ) * x 26 + (1442 : ℤ) * x 27 + (2076 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0173 x h
  have r3 := rank5_0268 x h
  have r4 := rank_127 x h
  have r5 := rank_146 x h
  have r6 := rank5_0678 x h
  have r7 := rank_175 x h
  have r8 := rank_180 x h
  have r9 := rank_191 x h
  have r10 := rank5_0941 x h
  have r11 := rank5_0980 x h
  linear_combination 9 * r0 + 13 * r1 + 64 * r2 + 24 * r3 + 107 * r4 + 13 * r5 + 18 * r6 + 27 * r7 + 9 * r8 + 15 * r9 + 13 * r10 + 5 * r11

theorem cut5_1058 (x : Coord) (h : Valid x) : (456092 : ℤ) ≤ (-350 : ℤ) * x 0 + (-250 : ℤ) * x 1 + (-153 : ℤ) * x 2 + (-60 : ℤ) * x 3 + (29 : ℤ) * x 7 + (8 : ℤ) * x 21 + (29 : ℤ) * x 24 + (53 : ℤ) * x 25 + (150 : ℤ) * x 26 + (223 : ℤ) * x 27 + (321 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_099 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0453 x h
  have r5 := rank_147 x h
  have r6 := rank_165 x h
  have r7 := rank5_0797 x h
  have r8 := rank5_0950 x h
  linear_combination 9 * r0 + 1 * r1 + 2 * r2 + 2 * r3 + 20 * r4 + 6 * r5 + 6 * r6 + 1 * r7 + 3 * r8

theorem cut5_1059 (x : Coord) (h : Valid x) : (474075 : ℤ) ≤ (-347 : ℤ) * x 0 + (-243 : ℤ) * x 1 + (-155 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (-23 : ℤ) * x 7 + (-37 : ℤ) * x 19 + (38 : ℤ) * x 21 + (52 : ℤ) * x 25 + (152 : ℤ) * x 26 + (256 : ℤ) * x 27 + (359 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank_121 x h
  have r6 := rank5_0852 x h
  have r7 := rank_171 x h
  have r8 := rank5_0867 x h
  have r9 := rank_180 x h
  have r10 := rank5_1039 x h
  linear_combination 9 * r0 + 2 * r1 + 2 * r2 + 14 * r3 + 1 * r4 + 4 * r5 + 1 * r6 + 15 * r7 + 1 * r8 + 2 * r9 + 1 * r10


end LeapsInBounds.Proofs.Golomb586Case5Direct
