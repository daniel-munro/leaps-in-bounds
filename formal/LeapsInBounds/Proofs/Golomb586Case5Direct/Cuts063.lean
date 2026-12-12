/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank044
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank086
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank101
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank128
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1260 (x : Coord) (h : Valid x) : (3563585 : ℤ) ≤ (-2652 : ℤ) * x 0 + (-1862 : ℤ) * x 1 + (-1137 : ℤ) * x 2 + (-347 : ℤ) * x 3 + (-196 : ℤ) * x 7 + (-157 : ℤ) * x 20 + (223 : ℤ) * x 21 + (347 : ℤ) * x 25 + (1137 : ℤ) * x 26 + (1927 : ℤ) * x 27 + (2717 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank5_0194 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank5_0649 x h
  have r7 := rank_148 x h
  have r8 := rank_180 x h
  have r9 := rank5_1055 x h
  linear_combination 16 * r0 + 14 * r1 + 43 * r2 + 27 * r3 + 85 * r4 + 27 * r5 + 65 * r6 + 48 * r7 + 43 * r8 + 27 * r9

theorem cut5_1261 (x : Coord) (h : Valid x) : (3561315 : ℤ) ≤ (-2759 : ℤ) * x 0 + (-1957 : ℤ) * x 1 + (-1155 : ℤ) * x 2 + (-353 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-84 : ℤ) * x 18 + (355 : ℤ) * x 21 + (353 : ℤ) * x 25 + (1050 : ℤ) * x 26 + (1852 : ℤ) * x 27 + (2654 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_107 x h
  have r4 := rank_113 x h
  have r5 := rank5_0289 x h
  have r6 := rank_121 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  have r9 := rank5_1055 x h
  linear_combination 16 * r0 + 3 * r1 + 68 * r2 + 17 * r3 + 42 * r4 + 17 * r5 + 105 * r6 + 48 * r7 + 68 * r8 + 17 * r9

theorem cut5_1262 (x : Coord) (h : Valid x) : (1718545 : ℤ) ≤ (-1289 : ℤ) * x 0 + (-895 : ℤ) * x 1 + (-501 : ℤ) * x 2 + (-197 : ℤ) * x 3 + (-142 : ℤ) * x 7 + (161 : ℤ) * x 16 + (-186 : ℤ) * x 21 + (197 : ℤ) * x 25 + (572 : ℤ) * x 26 + (949 : ℤ) * x 27 + (1331 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_115 x h
  have r5 := rank5_0467 x h
  have r6 := rank5_0707 x h
  have r7 := rank5_0767 x h
  have r8 := rank5_0813 x h
  have r9 := rank5_0843 x h
  linear_combination 16 * r0 + 10 * r1 + 8 * r2 + 16 * r3 + 12 * r4 + 71 * r5 + 19 * r6 + 17 * r7 + 12 * r8 + 16 * r9

theorem cut5_1263 (x : Coord) (h : Valid x) : (1724640 : ℤ) ≤ (-1289 : ℤ) * x 0 + (-895 : ℤ) * x 1 + (-572 : ℤ) * x 2 + (-197 : ℤ) * x 3 + (-71 : ℤ) * x 7 + (173 : ℤ) * x 16 + (-186 : ℤ) * x 21 + (197 : ℤ) * x 25 + (572 : ℤ) * x 26 + (937 : ℤ) * x 27 + (1331 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank5_0144 x h
  have r3 := rank_098 x h
  have r4 := rank_115 x h
  have r5 := rank5_0468 x h
  have r6 := rank5_0707 x h
  have r7 := rank5_0767 x h
  have r8 := rank5_0775 x h
  have r9 := rank5_0843 x h
  linear_combination 16 * r0 + 18 * r1 + 4 * r2 + 12 * r3 + 12 * r4 + 71 * r5 + 19 * r6 + 17 * r7 + 12 * r8 + 16 * r9

theorem cut5_1264 (x : Coord) (h : Valid x) : (1725664 : ℤ) ≤ (-1289 : ℤ) * x 0 + (-895 : ℤ) * x 1 + (-572 : ℤ) * x 2 + (-197 : ℤ) * x 3 + (-71 : ℤ) * x 7 + (169 : ℤ) * x 16 + (-186 : ℤ) * x 21 + (197 : ℤ) * x 25 + (572 : ℤ) * x 26 + (941 : ℤ) * x 27 + (1331 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0468 x h
  have r5 := rank5_0707 x h
  have r6 := rank5_0767 x h
  have r7 := rank5_0775 x h
  have r8 := rank5_0813 x h
  have r9 := rank5_0843 x h
  linear_combination 16 * r0 + 18 * r1 + 16 * r2 + 12 * r3 + 71 * r4 + 19 * r5 + 17 * r6 + 8 * r7 + 4 * r8 + 16 * r9

theorem cut5_1265 (x : Coord) (h : Valid x) : (2135742 : ℤ) ≤ (-1680 : ℤ) * x 0 + (-1198 : ℤ) * x 1 + (-716 : ℤ) * x 2 + (-250 : ℤ) * x 3 + (135 : ℤ) * x 7 + (114 : ℤ) * x 16 + (31 : ℤ) * x 21 + (234 : ℤ) * x 25 + (716 : ℤ) * x 26 + (1066 : ℤ) * x 27 + (1548 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank5_0767 x h
  have r8 := rank5_0841 x h
  linear_combination 16 * r0 + 41 * r1 + 1 * r2 + 12 * r3 + 91 * r4 + 16 * r5 + 7 * r6 + 41 * r7 + 16 * r8

theorem cut5_1266 (x : Coord) (h : Valid x) : (740546 : ℤ) ≤ (-572 : ℤ) * x 0 + (-406 : ℤ) * x 1 + (-240 : ℤ) * x 2 + (-90 : ℤ) * x 3 + (48 : ℤ) * x 7 + (-64 : ℤ) * x 21 + (61 : ℤ) * x 23 + (74 : ℤ) * x 25 + (240 : ℤ) * x 26 + (403 : ℤ) * x 27 + (546 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0125 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0623 x h
  have r5 := rank_148 x h
  have r6 := rank5_0820 x h
  linear_combination 16 * r0 + 3 * r1 + 4 * r2 + 31 * r3 + 3 * r4 + 6 * r5 + 20 * r6

theorem cut5_1267 (x : Coord) (h : Valid x) : (6735367 : ℤ) ≤ (-5169 : ℤ) * x 0 + (-3533 : ℤ) * x 1 + (-2144 : ℤ) * x 2 + (-508 : ℤ) * x 3 + (-302 : ℤ) * x 7 + (286 : ℤ) * x 21 + (-700 : ℤ) * x 23 + (706 : ℤ) * x 25 + (2168 : ℤ) * x 26 + (3780 : ℤ) * x 27 + (5416 : ℤ) * x 28 := by
  have r0 := rank5_0135 x h
  have r1 := rank5_0137 x h
  have r2 := rank5_0138 x h
  have r3 := rank5_0252 x h
  have r4 := rank_113 x h
  have r5 := rank5_0366 x h
  have r6 := rank5_0368 x h
  have r7 := rank5_0571 x h
  have r8 := rank5_0666 x h
  have r9 := rank_157 x h
  have r10 := rank5_0843 x h
  have r11 := rank5_0951 x h
  have r12 := rank5_1048 x h
  linear_combination 16 * r0 + 119 * r1 + 137 * r2 + 78 * r3 + 118 * r4 + 6 * r5 + 10 * r6 + 24 * r7 + 112 * r8 + 78 * r9 + 24 * r10 + 80 * r11 + 16 * r12

theorem cut5_1268 (x : Coord) (h : Valid x) : (7000956 : ℤ) ≤ (-5350 : ℤ) * x 0 + (-3650 : ℤ) * x 1 + (-2214 : ℤ) * x 2 + (-540 : ℤ) * x 3 + (-374 : ℤ) * x 7 + (274 : ℤ) * x 21 + (-697 : ℤ) * x 23 + (741 : ℤ) * x 25 + (2256 : ℤ) * x 26 + (3940 : ℤ) * x 27 + (5614 : ℤ) * x 28 := by
  have r0 := rank5_0135 x h
  have r1 := rank5_0137 x h
  have r2 := rank5_0138 x h
  have r3 := rank5_0252 x h
  have r4 := rank_113 x h
  have r5 := rank5_0365 x h
  have r6 := rank5_0410 x h
  have r7 := rank5_0458 x h
  have r8 := rank5_0651 x h
  have r9 := rank5_0666 x h
  have r10 := rank_157 x h
  have r11 := rank5_0843 x h
  have r12 := rank5_0951 x h
  have r13 := rank5_1048 x h
  linear_combination 16 * r0 + 123 * r1 + 143 * r2 + 73 * r3 + 111 * r4 + 16 * r5 + 16 * r6 + 26 * r7 + 16 * r8 + 109 * r9 + 73 * r10 + 16 * r11 + 96 * r12 + 16 * r13

theorem cut5_1269 (x : Coord) (h : Valid x) : (7004310 : ℤ) ≤ (-5350 : ℤ) * x 0 + (-3650 : ℤ) * x 1 + (-2214 : ℤ) * x 2 + (-540 : ℤ) * x 3 + (-374 : ℤ) * x 7 + (248 : ℤ) * x 21 + (-697 : ℤ) * x 23 + (741 : ℤ) * x 25 + (2256 : ℤ) * x 26 + (3940 : ℤ) * x 27 + (5640 : ℤ) * x 28 := by
  have r0 := rank5_0135 x h
  have r1 := rank5_0137 x h
  have r2 := rank5_0138 x h
  have r3 := rank5_0252 x h
  have r4 := rank_113 x h
  have r5 := rank5_0365 x h
  have r6 := rank5_0410 x h
  have r7 := rank5_0483 x h
  have r8 := rank5_0651 x h
  have r9 := rank5_0666 x h
  have r10 := rank_157 x h
  have r11 := rank5_0843 x h
  have r12 := rank5_0951 x h
  have r13 := rank5_1048 x h
  linear_combination 16 * r0 + 123 * r1 + 143 * r2 + 73 * r3 + 111 * r4 + 16 * r5 + 16 * r6 + 26 * r7 + 16 * r8 + 109 * r9 + 73 * r10 + 16 * r11 + 96 * r12 + 16 * r13

theorem cut5_1270 (x : Coord) (h : Valid x) : (596935 : ℤ) ≤ (-437 : ℤ) * x 0 + (-305 : ℤ) * x 1 + (-184 : ℤ) * x 2 + (-66 : ℤ) * x 3 + (-26 : ℤ) * x 7 + (-20 : ℤ) * x 15 + (-38 : ℤ) * x 21 + (86 : ℤ) * x 25 + (198 : ℤ) * x 26 + (330 : ℤ) * x 27 + (462 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank5_0353 x h
  have r3 := rank5_0477 x h
  have r4 := rank_133 x h
  have r5 := rank5_0633 x h
  have r6 := rank5_0634 x h
  have r7 := rank5_0693 x h
  have r8 := rank_185 x h
  have r9 := rank_191 x h
  linear_combination 16 * r0 + 2 * r1 + 2 * r2 + 14 * r3 + 10 * r4 + 1 * r5 + 3 * r6 + 4 * r7 + 8 * r8 + 6 * r9

theorem cut5_1271 (x : Coord) (h : Valid x) : (598741 : ℤ) ≤ (-437 : ℤ) * x 0 + (-305 : ℤ) * x 1 + (-198 : ℤ) * x 2 + (-66 : ℤ) * x 3 + (-12 : ℤ) * x 7 + (-20 : ℤ) * x 15 + (-38 : ℤ) * x 21 + (86 : ℤ) * x 25 + (198 : ℤ) * x 26 + (330 : ℤ) * x 27 + (462 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank5_0353 x h
  have r3 := rank5_0478 x h
  have r4 := rank_133 x h
  have r5 := rank5_0633 x h
  have r6 := rank5_0634 x h
  have r7 := rank5_0693 x h
  have r8 := rank_185 x h
  have r9 := rank_191 x h
  linear_combination 16 * r0 + 2 * r1 + 2 * r2 + 14 * r3 + 10 * r4 + 1 * r5 + 3 * r6 + 4 * r7 + 8 * r8 + 6 * r9

theorem cut5_1272 (x : Coord) (h : Valid x) : (1340140 : ℤ) ≤ (-1005 : ℤ) * x 0 + (-707 : ℤ) * x 1 + (-422 : ℤ) * x 2 + (-149 : ℤ) * x 3 + (-149 : ℤ) * x 7 + (115 : ℤ) * x 12 + (92 : ℤ) * x 21 + (149 : ℤ) * x 25 + (409 : ℤ) * x 26 + (690 : ℤ) * x 27 + (977 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0162 x h
  have r2 := rank5_0194 x h
  have r3 := rank5_0198 x h
  have r4 := rank5_0248 x h
  have r5 := rank_115 x h
  have r6 := rank5_0580 x h
  have r7 := rank5_0754 x h
  have r8 := rank5_0755 x h
  have r9 := rank5_0804 x h
  have r10 := rank5_0806 x h
  have r11 := rank5_0831 x h
  have r12 := rank5_1055 x h
  linear_combination 16 * r0 + 4 * r1 + 12 * r2 + 1 * r3 + 4 * r4 + 49 * r5 + 8 * r6 + 25 * r7 + 13 * r8 + 4 * r9 + 5 * r10 + 7 * r11 + 1 * r12

theorem cut5_1273 (x : Coord) (h : Valid x) : (1187015 : ℤ) ≤ (-898 : ℤ) * x 0 + (-645 : ℤ) * x 1 + (-387 : ℤ) * x 2 + (-144 : ℤ) * x 3 + (14 : ℤ) * x 7 + (47 : ℤ) * x 21 + (83 : ℤ) * x 24 + (129 : ℤ) * x 25 + (382 : ℤ) * x 26 + (598 : ℤ) * x 27 + (821 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0251 x h
  have r4 := rank5_0327 x h
  have r5 := rank5_0329 x h
  have r6 := rank_120 x h
  have r7 := rank5_0453 x h
  have r8 := rank5_0622 x h
  have r9 := rank_165 x h
  have r10 := rank5_0807 x h
  have r11 := rank5_0833 x h
  have r12 := rank5_1055 x h
  linear_combination 16 * r0 + 15 * r1 + 1 * r2 + 4 * r3 + 6 * r4 + 5 * r5 + 5 * r6 + 33 * r7 + 15 * r8 + 4 * r9 + 5 * r10 + 15 * r11 + 5 * r12

theorem cut5_1274 (x : Coord) (h : Valid x) : (725816 : ℤ) ≤ (-533 : ℤ) * x 0 + (-371 : ℤ) * x 1 + (-236 : ℤ) * x 2 + (-81 : ℤ) * x 3 + (-72 : ℤ) * x 7 + (21 : ℤ) * x 11 + (55 : ℤ) * x 21 + (81 : ℤ) * x 25 + (236 : ℤ) * x 26 + (370 : ℤ) * x 27 + (530 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_101 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank5_0270 x h
  have r5 := rank5_0395 x h
  have r6 := rank_118 x h
  have r7 := rank5_0796 x h
  have r8 := rank_168 x h
  have r9 := rank_175 x h
  have r10 := rank_180 x h
  have r11 := rank5_1028 x h
  linear_combination 16 * r0 + 4 * r1 + 1 * r2 + 21 * r3 + 1 * r4 + 1 * r5 + 6 * r6 + 27 * r7 + 1 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut5_1275 (x : Coord) (h : Valid x) : (1907803 : ℤ) ≤ (-1433 : ℤ) * x 0 + (-989 : ℤ) * x 1 + (-545 : ℤ) * x 2 + (-200 : ℤ) * x 3 + (-212 : ℤ) * x 7 + (63 : ℤ) * x 15 + (62 : ℤ) * x 21 + (217 : ℤ) * x 25 + (615 : ℤ) * x 26 + (989 : ℤ) * x 27 + (1433 : ℤ) * x 28 := by
  have r0 := rank5_0027 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank5_0925 x h
  have r8 := rank5_0960 x h
  linear_combination 17 * r0 + 30 * r1 + 17 * r2 + 3 * r3 + 17 * r4 + 70 * r5 + 22 * r6 + 17 * r7 + 29 * r8

theorem cut5_1276 (x : Coord) (h : Valid x) : (1916763 : ℤ) ≤ (-1433 : ℤ) * x 0 + (-989 : ℤ) * x 1 + (-545 : ℤ) * x 2 + (-200 : ℤ) * x 3 + (-212 : ℤ) * x 7 + (63 : ℤ) * x 15 + (-8 : ℤ) * x 21 + (217 : ℤ) * x 25 + (615 : ℤ) * x 26 + (1059 : ℤ) * x 27 + (1433 : ℤ) * x 28 := by
  have r0 := rank5_0027 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank5_0458 x h
  have r6 := rank_148 x h
  have r7 := rank5_0925 x h
  have r8 := rank5_0960 x h
  linear_combination 17 * r0 + 30 * r1 + 17 * r2 + 3 * r3 + 17 * r4 + 70 * r5 + 22 * r6 + 17 * r7 + 29 * r8

theorem cut5_1277 (x : Coord) (h : Valid x) : (1914417 : ℤ) ≤ (-1433 : ℤ) * x 0 + (-1059 : ℤ) * x 1 + (-615 : ℤ) * x 2 + (-200 : ℤ) * x 3 + (8 : ℤ) * x 7 + (-80 : ℤ) * x 13 + (195 : ℤ) * x 21 + (217 : ℤ) * x 25 + (545 : ℤ) * x 26 + (989 : ℤ) * x 27 + (1433 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_120 x h
  have r6 := rank_148 x h
  have r7 := rank5_0936 x h
  have r8 := rank5_0979 x h
  linear_combination 17 * r0 + 17 * r1 + 13 * r2 + 17 * r3 + 20 * r4 + 70 * r5 + 22 * r6 + 17 * r7 + 29 * r8

theorem cut5_1278 (x : Coord) (h : Valid x) : (1924846 : ℤ) ≤ (-1503 : ℤ) * x 0 + (-1059 : ℤ) * x 1 + (-615 : ℤ) * x 2 + (-171 : ℤ) * x 3 + (78 : ℤ) * x 7 + (-109 : ℤ) * x 13 + (125 : ℤ) * x 21 + (217 : ℤ) * x 25 + (615 : ℤ) * x 26 + (989 : ℤ) * x 27 + (1433 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank5_0170 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_127 x h
  have r6 := rank_148 x h
  have r7 := rank5_0936 x h
  have r8 := rank5_0978 x h
  linear_combination 17 * r0 + 30 * r1 + 16 * r2 + 1 * r3 + 20 * r4 + 70 * r5 + 22 * r6 + 17 * r7 + 29 * r8

theorem cut5_1279 (x : Coord) (h : Valid x) : (1927918 : ℤ) ≤ (-1503 : ℤ) * x 0 + (-1059 : ℤ) * x 1 + (-615 : ℤ) * x 2 + (-217 : ℤ) * x 3 + (78 : ℤ) * x 7 + (-63 : ℤ) * x 13 + (195 : ℤ) * x 21 + (217 : ℤ) * x 25 + (545 : ℤ) * x 26 + (989 : ℤ) * x 27 + (1433 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank5_0937 x h
  have r7 := rank5_0979 x h
  linear_combination 17 * r0 + 30 * r1 + 17 * r2 + 20 * r3 + 70 * r4 + 22 * r5 + 17 * r6 + 29 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
