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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank039
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank101
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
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

theorem cut5_0980 (x : Coord) (h : Valid x) : (473321 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (-37 : ℤ) * x 7 + (-12 : ℤ) * x 10 + (-20 : ℤ) * x 21 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_142 x h
  have r5 := rank_185 x h
  have r6 := rank_191 x h
  linear_combination 6 * r0 + 7 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 5 * r5 + 7 * r6

theorem cut5_0981 (x : Coord) (h : Valid x) : (17204212 : ℤ) ≤ (-15512 : ℤ) * x 0 + (-10422 : ℤ) * x 1 + (-5332 : ℤ) * x 2 + (-407 : ℤ) * x 3 + (2632 : ℤ) * x 4 + (-759 : ℤ) * x 7 + (744 : ℤ) * x 21 + (242 : ℤ) * x 25 + (5003 : ℤ) * x 26 + (9390 : ℤ) * x 27 + (14421 : ℤ) * x 28 := by
  have r0 := rank5_0008 x h
  have r1 := rank5_0009 x h
  have r2 := rank5_0070 x h
  have r3 := rank_097 x h
  have r4 := rank_098 x h
  have r5 := rank_101 x h
  have r6 := rank_102 x h
  have r7 := rank5_0246 x h
  have r8 := rank5_0327 x h
  have r9 := rank5_0329 x h
  have r10 := rank5_0453 x h
  have r11 := rank5_0600 x h
  have r12 := rank5_0808 x h
  have r13 := rank5_0893 x h
  have r14 := rank5_1055 x h
  linear_combination 7 * r0 + 322 * r1 + 329 * r2 + 292 * r3 + 110 * r4 + 51 * r5 + 4 * r6 + 59 * r7 + 393 * r8 + 55 * r9 + 212 * r10 + 385 * r11 + 106 * r12 + 165 * r13 + 55 * r14

theorem cut5_0982 (x : Coord) (h : Valid x) : (1277723 : ℤ) ≤ (-946 : ℤ) * x 0 + (-652 : ℤ) * x 1 + (-370 : ℤ) * x 2 + (-126 : ℤ) * x 3 + (-105 : ℤ) * x 7 + (-91 : ℤ) * x 14 + (76 : ℤ) * x 21 + (172 : ℤ) * x 25 + (420 : ℤ) * x 26 + (664 : ℤ) * x 27 + (958 : ℤ) * x 28 := by
  have r0 := rank5_0034 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_102 x h
  have r4 := rank5_0262 x h
  have r5 := rank_112 x h
  have r6 := rank5_0440 x h
  have r7 := rank_123 x h
  have r8 := rank_161 x h
  have r9 := rank5_0945 x h
  linear_combination 7 * r0 + 2 * r1 + 24 * r2 + 1 * r3 + 12 * r4 + 5 * r5 + 21 * r6 + 29 * r7 + 21 * r8 + 25 * r9

theorem cut5_0983 (x : Coord) (h : Valid x) : (1075960 : ℤ) ≤ (-833 : ℤ) * x 0 + (-589 : ℤ) * x 1 + (-345 : ℤ) * x 2 + (-110 : ℤ) * x 3 + (48 : ℤ) * x 7 + (-60 : ℤ) * x 13 + (75 : ℤ) * x 21 + (127 : ℤ) * x 25 + (345 : ℤ) * x 26 + (549 : ℤ) * x 27 + (793 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank5_0170 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank5_0936 x h
  have r8 := rank5_0938 x h
  have r9 := rank5_0979 x h
  linear_combination 7 * r0 + 10 * r1 + 17 * r2 + 10 * r3 + 40 * r4 + 10 * r5 + 2 * r6 + 7 * r7 + 10 * r8 + 9 * r9

theorem cut5_0984 (x : Coord) (h : Valid x) : (2354503 : ℤ) ≤ (-1764 : ℤ) * x 0 + (-1228 : ℤ) * x 1 + (-692 : ℤ) * x 2 + (-231 : ℤ) * x 3 + (-198 : ℤ) * x 7 + (119 : ℤ) * x 21 + (-100 : ℤ) * x 22 + (335 : ℤ) * x 25 + (767 : ℤ) * x 26 + (1228 : ℤ) * x 27 + (1764 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_094 x h
  have r2 := rank_111 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  have r7 := rank5_0951 x h
  linear_combination 7 * r0 + 4 * r1 + 50 * r2 + 45 * r3 + 75 * r4 + 33 * r5 + 50 * r6 + 4 * r7

theorem cut5_0985 (x : Coord) (h : Valid x) : (1361976 : ℤ) ≤ (-1051 : ℤ) * x 0 + (-737 : ℤ) * x 1 + (-450 : ℤ) * x 2 + (-136 : ℤ) * x 3 + (95 : ℤ) * x 6 + (-94 : ℤ) * x 7 + (94 : ℤ) * x 21 + (136 : ℤ) * x 25 + (450 : ℤ) * x 26 + (717 : ℤ) * x 27 + (976 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_101 x h
  have r2 := rank5_0238 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0289 x h
  have r5 := rank_148 x h
  have r6 := rank5_0796 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 7 * r0 + 12 * r1 + 20 * r2 + 55 * r3 + 3 * r4 + 21 * r5 + 27 * r6 + 9 * r7 + 3 * r8

theorem cut5_0986 (x : Coord) (h : Valid x) : (1728996 : ℤ) ≤ (-1344 : ℤ) * x 0 + (-952 : ℤ) * x 1 + (-560 : ℤ) * x 2 + (-175 : ℤ) * x 3 + (56 : ℤ) * x 7 + (-84 : ℤ) * x 16 + (187 : ℤ) * x 21 + (175 : ℤ) * x 25 + (507 : ℤ) * x 26 + (899 : ℤ) * x 27 + (1291 : ℤ) * x 28 := by
  have r0 := rank5_0051 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0191 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0397 x h
  have r6 := rank_121 x h
  have r7 := rank5_0662 x h
  have r8 := rank_148 x h
  have r9 := rank5_0752 x h
  have r10 := rank_180 x h
  linear_combination 7 * r0 + 1 * r1 + 7 * r2 + 30 * r3 + 33 * r4 + 37 * r5 + 16 * r6 + 7 * r7 + 14 * r8 + 7 * r9 + 37 * r10

theorem cut5_0987 (x : Coord) (h : Valid x) : (1227361 : ℤ) ≤ (-903 : ℤ) * x 0 + (-625 : ℤ) * x 1 + (-401 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-46 : ℤ) * x 7 + (19 : ℤ) * x 16 + (-94 : ℤ) * x 21 + (152 : ℤ) * x 25 + (401 : ℤ) * x 26 + (679 : ℤ) * x 27 + (957 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank5_0349 x h
  have r4 := rank_133 x h
  have r5 := rank_158 x h
  have r6 := rank5_0838 x h
  have r7 := rank5_0840 x h
  have r8 := rank_177 x h
  have r9 := rank_189 x h
  linear_combination 7 * r0 + 15 * r1 + 15 * r2 + 5 * r3 + 54 * r4 + 16 * r5 + 5 * r6 + 7 * r7 + 7 * r8 + 8 * r9

theorem cut5_0988 (x : Coord) (h : Valid x) : (1667547 : ℤ) ≤ (-1280 : ℤ) * x 0 + (-904 : ℤ) * x 1 + (-528 : ℤ) * x 2 + (-190 : ℤ) * x 3 + (-16 : ℤ) * x 7 + (118 : ℤ) * x 15 + (-68 : ℤ) * x 21 + (166 : ℤ) * x 25 + (528 : ℤ) * x 26 + (899 : ℤ) * x 27 + (1275 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0062 x h
  have r2 := rank5_0132 x h
  have r3 := rank5_0145 x h
  have r4 := rank5_0146 x h
  have r5 := rank_113 x h
  have r6 := rank_136 x h
  have r7 := rank5_0573 x h
  have r8 := rank5_0652 x h
  have r9 := rank5_0671 x h
  have r10 := rank5_0881 x h
  have r11 := rank5_0897 x h
  have r12 := rank5_0960 x h
  linear_combination 7 * r0 + 5 * r1 + 12 * r2 + 5 * r3 + 24 * r4 + 21 * r5 + 49 * r6 + 5 * r7 + 12 * r8 + 10 * r9 + 12 * r10 + 12 * r11 + 14 * r12

theorem cut5_0989 (x : Coord) (h : Valid x) : (1874347 : ℤ) ≤ (-1442 : ℤ) * x 0 + (-1016 : ℤ) * x 1 + (-590 : ℤ) * x 2 + (-227 : ℤ) * x 3 + (58 : ℤ) * x 7 + (52 : ℤ) * x 15 + (-117 : ℤ) * x 21 + (234 : ℤ) * x 25 + (590 : ℤ) * x 26 + (1016 : ℤ) * x 27 + (1442 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0100 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank5_0926 x h
  have r8 := rank5_0960 x h
  linear_combination 7 * r0 + 7 * r1 + 34 * r2 + 14 * r3 + 12 * r4 + 76 * r5 + 25 * r6 + 14 * r7 + 24 * r8

theorem cut5_0990 (x : Coord) (h : Valid x) : (1853505 : ℤ) ≤ (-1366 : ℤ) * x 0 + (-940 : ℤ) * x 1 + (-590 : ℤ) * x 2 + (-220 : ℤ) * x 3 + (-101 : ℤ) * x 7 + (52 : ℤ) * x 15 + (-117 : ℤ) * x 21 + (234 : ℤ) * x 25 + (590 : ℤ) * x 26 + (1016 : ℤ) * x 27 + (1442 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0102 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_158 x h
  have r7 := rank5_0925 x h
  have r8 := rank5_0926 x h
  have r9 := rank5_0960 x h
  linear_combination 7 * r0 + 7 * r1 + 34 * r2 + 14 * r3 + 12 * r4 + 76 * r5 + 25 * r6 + 7 * r7 + 7 * r8 + 24 * r9

theorem cut5_0991 (x : Coord) (h : Valid x) : (1453689 : ℤ) ≤ (-1134 : ℤ) * x 0 + (-796 : ℤ) * x 1 + (-458 : ℤ) * x 2 + (-120 : ℤ) * x 3 + (81 : ℤ) * x 7 + (-84 : ℤ) * x 13 + (-73 : ℤ) * x 21 + (196 : ℤ) * x 25 + (458 : ℤ) * x 26 + (796 : ℤ) * x 27 + (1134 : ℤ) * x 28 := by
  have r0 := rank5_0066 x h
  have r1 := rank5_0104 x h
  have r2 := rank5_0153 x h
  have r3 := rank_097 x h
  have r4 := rank5_0263 x h
  have r5 := rank_113 x h
  have r6 := rank_136 x h
  have r7 := rank5_0527 x h
  have r8 := rank5_0528 x h
  have r9 := rank5_0709 x h
  have r10 := rank_198 x h
  have r11 := rank5_0978 x h
  linear_combination 7 * r0 + 7 * r1 + 29 * r2 + 8 * r3 + 6 * r4 + 5 * r5 + 38 * r6 + 6 * r7 + 14 * r8 + 20 * r9 + 14 * r10 + 15 * r11

theorem cut5_0992 (x : Coord) (h : Valid x) : (1456209 : ℤ) ≤ (-1134 : ℤ) * x 0 + (-796 : ℤ) * x 1 + (-458 : ℤ) * x 2 + (-120 : ℤ) * x 3 + (81 : ℤ) * x 7 + (-98 : ℤ) * x 13 + (-59 : ℤ) * x 21 + (196 : ℤ) * x 25 + (458 : ℤ) * x 26 + (796 : ℤ) * x 27 + (1134 : ℤ) * x 28 := by
  have r0 := rank5_0066 x h
  have r1 := rank5_0104 x h
  have r2 := rank5_0153 x h
  have r3 := rank_097 x h
  have r4 := rank5_0263 x h
  have r5 := rank_113 x h
  have r6 := rank_136 x h
  have r7 := rank5_0527 x h
  have r8 := rank5_0528 x h
  have r9 := rank5_0709 x h
  have r10 := rank5_0977 x h
  have r11 := rank5_0978 x h
  linear_combination 7 * r0 + 7 * r1 + 29 * r2 + 8 * r3 + 6 * r4 + 5 * r5 + 38 * r6 + 6 * r7 + 14 * r8 + 20 * r9 + 14 * r10 + 15 * r11

theorem cut5_0993 (x : Coord) (h : Valid x) : (953234 : ℤ) ≤ (-728 : ℤ) * x 0 + (-510 : ℤ) * x 1 + (-299 : ℤ) * x 2 + (-102 : ℤ) * x 3 + (-121 : ℤ) * x 7 + (120 : ℤ) * x 10 + (37 : ℤ) * x 21 + (93 : ℤ) * x 25 + (306 : ℤ) * x 26 + (496 : ℤ) * x 27 + (708 : ℤ) * x 28 := by
  have r0 := rank_090 x h
  have r1 := rank5_0158 x h
  have r2 := rank_099 x h
  have r3 := rank5_0237 x h
  have r4 := rank5_0246 x h
  have r5 := rank_113 x h
  have r6 := rank_115 x h
  have r7 := rank5_0438 x h
  have r8 := rank5_0645 x h
  have r9 := rank_150 x h
  have r10 := rank_178 x h
  have r11 := rank5_0891 x h
  have r12 := rank5_0962 x h
  have r13 := rank5_1034 x h
  have r14 := rank5_1048 x h
  linear_combination 7 * r0 + 3 * r1 + 16 * r2 + 9 * r3 + 1 * r4 + 3 * r5 + 14 * r6 + 19 * r7 + 7 * r8 + 9 * r9 + 2 * r10 + 7 * r11 + 5 * r12 + 5 * r13 + 2 * r14

theorem cut5_0994 (x : Coord) (h : Valid x) : (1411386 : ℤ) ≤ (-1076 : ℤ) * x 0 + (-738 : ℤ) * x 1 + (-420 : ℤ) * x 2 + (-120 : ℤ) * x 3 + (-73 : ℤ) * x 7 + (-88 : ℤ) * x 21 + (-49 : ℤ) * x 24 + (176 : ℤ) * x 25 + (458 : ℤ) * x 26 + (796 : ℤ) * x 27 + (1134 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_137 x h
  have r6 := rank_154 x h
  have r7 := rank_185 x h
  have r8 := rank5_0917 x h
  linear_combination 7 * r0 + 7 * r1 + 37 * r2 + 11 * r3 + 38 * r4 + 20 * r5 + 20 * r6 + 20 * r7 + 9 * r8

theorem cut5_0995 (x : Coord) (h : Valid x) : (1416326 : ℤ) ≤ (-1076 : ℤ) * x 0 + (-738 : ℤ) * x 1 + (-458 : ℤ) * x 2 + (-120 : ℤ) * x 3 + (-35 : ℤ) * x 7 + (-88 : ℤ) * x 21 + (-49 : ℤ) * x 24 + (176 : ℤ) * x 25 + (458 : ℤ) * x 26 + (796 : ℤ) * x 27 + (1134 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_137 x h
  have r6 := rank_154 x h
  have r7 := rank_185 x h
  have r8 := rank5_0917 x h
  linear_combination 7 * r0 + 7 * r1 + 37 * r2 + 11 * r3 + 38 * r4 + 20 * r5 + 20 * r6 + 20 * r7 + 9 * r8

theorem cut5_0996 (x : Coord) (h : Valid x) : (1431620 : ℤ) ≤ (-1134 : ℤ) * x 0 + (-796 : ℤ) * x 1 + (-458 : ℤ) * x 2 + (-120 : ℤ) * x 3 + (81 : ℤ) * x 7 + (-88 : ℤ) * x 21 + (-49 : ℤ) * x 24 + (176 : ℤ) * x 25 + (458 : ℤ) * x 26 + (796 : ℤ) * x 27 + (1134 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank_154 x h
  have r7 := rank_185 x h
  have r8 := rank5_0917 x h
  linear_combination 7 * r0 + 7 * r1 + 37 * r2 + 11 * r3 + 38 * r4 + 20 * r5 + 20 * r6 + 20 * r7 + 9 * r8

theorem cut5_0997 (x : Coord) (h : Valid x) : (5075232 : ℤ) ≤ (-3713 : ℤ) * x 0 + (-2583 : ℤ) * x 1 + (-1479 : ℤ) * x 2 + (-516 : ℤ) * x 3 + (-382 : ℤ) * x 7 + (-317 : ℤ) * x 15 + (-106 : ℤ) * x 21 + (768 : ℤ) * x 25 + (1646 : ℤ) * x 26 + (2776 : ℤ) * x 27 + (3906 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_101 x h
  have r4 := rank_110 x h
  have r5 := rank5_0215 x h
  have r6 := rank5_0225 x h
  have r7 := rank5_0278 x h
  have r8 := rank5_0477 x h
  have r9 := rank5_0500 x h
  have r10 := rank5_0637 x h
  have r11 := rank5_0730 x h
  have r12 := rank_191 x h
  linear_combination 7 * r0 + 7 * r1 + 41 * r2 + 20 * r3 + 26 * r4 + 23 * r5 + 26 * r6 + 52 * r7 + 147 * r8 + 20 * r9 + 26 * r10 + 49 * r11 + 121 * r12

theorem cut5_0998 (x : Coord) (h : Valid x) : (3638917 : ℤ) ≤ (-2676 : ℤ) * x 0 + (-1858 : ℤ) * x 1 + (-1178 : ℤ) * x 2 + (-360 : ℤ) * x 3 + (-95 : ℤ) * x 7 + (-129 : ℤ) * x 10 + (-188 : ℤ) * x 21 + (456 : ℤ) * x 25 + (1218 : ℤ) * x 26 + (1996 : ℤ) * x 27 + (2814 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_141 x h
  have r6 := rank_191 x h
  have r7 := rank5_0951 x h
  have r8 := rank5_1010 x h
  linear_combination 7 * r0 + 7 * r1 + 97 * r2 + 31 * r3 + 138 * r4 + 40 * r5 + 40 * r6 + 9 * r7 + 40 * r8

theorem cut5_0999 (x : Coord) (h : Valid x) : (1834959 : ℤ) ≤ (-1339 : ℤ) * x 0 + (-923 : ℤ) * x 1 + (-587 : ℤ) * x 2 + (-212 : ℤ) * x 3 + (-142 : ℤ) * x 7 + (-58 : ℤ) * x 21 + (152 : ℤ) * x 23 + (200 : ℤ) * x 25 + (587 : ℤ) * x 26 + (953 : ℤ) * x 27 + (1369 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0074 x h
  have r2 := rank5_0125 x h
  have r3 := rank_115 x h
  have r4 := rank5_0318 x h
  have r5 := rank_133 x h
  have r6 := rank5_0593 x h
  have r7 := rank_148 x h
  have r8 := rank5_0793 x h
  have r9 := rank5_0951 x h
  linear_combination 7 * r0 + 34 * r1 + 10 * r2 + 30 * r3 + 5 * r4 + 45 * r5 + 5 * r6 + 8 * r7 + 35 * r8 + 29 * r9


end LeapsInBounds.Proofs.Golomb586Case5Direct
