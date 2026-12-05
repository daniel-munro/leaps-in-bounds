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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank101
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank125
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1180 (x : Coord) (h : Valid x) : (1457151 : ℤ) ≤ (-1143 : ℤ) * x 0 + (-811 : ℤ) * x 1 + (-479 : ℤ) * x 2 + (-166 : ℤ) * x 3 + (103 : ℤ) * x 7 + (76 : ℤ) * x 16 + (-116 : ℤ) * x 21 + (147 : ℤ) * x 25 + (479 : ℤ) * x 26 + (791 : ℤ) * x 27 + (1119 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_139 x h
  have r5 := rank_145 x h
  have r6 := rank_149 x h
  have r7 := rank5_0767 x h
  have r8 := rank5_0815 x h
  have r9 := rank5_0840 x h
  linear_combination 13 * r0 + 30 * r1 + 5 * r2 + 53 * r3 + 13 * r4 + 13 * r5 + 6 * r6 + 20 * r7 + 4 * r8 + 9 * r9

theorem cut5_1181 (x : Coord) (h : Valid x) : (1457061 : ℤ) ≤ (-1143 : ℤ) * x 0 + (-811 : ℤ) * x 1 + (-479 : ℤ) * x 2 + (-166 : ℤ) * x 3 + (103 : ℤ) * x 7 + (76 : ℤ) * x 16 + (-116 : ℤ) * x 21 + (153 : ℤ) * x 25 + (479 : ℤ) * x 26 + (791 : ℤ) * x 27 + (1113 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_139 x h
  have r5 := rank_145 x h
  have r6 := rank_158 x h
  have r7 := rank5_0767 x h
  have r8 := rank5_0815 x h
  have r9 := rank5_0840 x h
  linear_combination 13 * r0 + 30 * r1 + 5 * r2 + 53 * r3 + 13 * r4 + 13 * r5 + 6 * r6 + 20 * r7 + 10 * r8 + 3 * r9

theorem cut5_1182 (x : Coord) (h : Valid x) : (1454277 : ℤ) ≤ (-1077 : ℤ) * x 0 + (-745 : ℤ) * x 1 + (-479 : ℤ) * x 2 + (-179 : ℤ) * x 3 + (-47 : ℤ) * x 7 + (112 : ℤ) * x 16 + (-182 : ℤ) * x 21 + (166 : ℤ) * x 25 + (479 : ℤ) * x 26 + (811 : ℤ) * x 27 + (1141 : ℤ) * x 28 := by
  have r0 := rank5_0058 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0468 x h
  have r5 := rank_158 x h
  have r6 := rank5_0811 x h
  have r7 := rank5_0838 x h
  have r8 := rank5_0840 x h
  have r9 := rank5_0843 x h
  linear_combination 13 * r0 + 17 * r1 + 13 * r2 + 5 * r3 + 66 * r4 + 19 * r5 + 2 * r6 + 5 * r7 + 13 * r8 + 13 * r9

theorem cut5_1183 (x : Coord) (h : Valid x) : (705207 : ℤ) ≤ (-551 : ℤ) * x 0 + (-391 : ℤ) * x 1 + (-231 : ℤ) * x 2 + (-93 : ℤ) * x 3 + (57 : ℤ) * x 7 + (-2 : ℤ) * x 21 + (43 : ℤ) * x 23 + (80 : ℤ) * x 25 + (231 : ℤ) * x 26 + (357 : ℤ) * x 27 + (500 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_158 x h
  have r5 := rank5_0820 x h
  linear_combination 13 * r0 + 6 * r1 + 1 * r2 + 34 * r3 + 9 * r4 + 17 * r5

theorem cut5_1184 (x : Coord) (h : Valid x) : (1996266 : ℤ) ≤ (-1461 : ℤ) * x 0 + (-1007 : ℤ) * x 1 + (-593 : ℤ) * x 2 + (-233 : ℤ) * x 3 + (-213 : ℤ) * x 7 + (-17 : ℤ) * x 21 + (158 : ℤ) * x 23 + (220 : ℤ) * x 25 + (643 : ℤ) * x 26 + (1052 : ℤ) * x 27 + (1451 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0074 x h
  have r2 := rank5_0125 x h
  have r3 := rank5_0130 x h
  have r4 := rank_115 x h
  have r5 := rank5_0360 x h
  have r6 := rank5_0458 x h
  have r7 := rank_148 x h
  have r8 := rank5_0793 x h
  have r9 := rank_180 x h
  have r10 := rank_198 x h
  have r11 := rank5_0951 x h
  have r12 := rank5_0959 x h
  linear_combination 13 * r0 + 31 * r1 + 5 * r2 + 5 * r3 + 35 * r4 + 5 * r5 + 50 * r6 + 12 * r7 + 40 * r8 + 5 * r9 + 5 * r10 + 16 * r11 + 5 * r12

theorem cut5_1185 (x : Coord) (h : Valid x) : (2026966 : ℤ) ≤ (-1496 : ℤ) * x 0 + (-1032 : ℤ) * x 1 + (-643 : ℤ) * x 2 + (-228 : ℤ) * x 3 + (-108 : ℤ) * x 7 + (-147 : ℤ) * x 21 + (158 : ℤ) * x 23 + (210 : ℤ) * x 25 + (643 : ℤ) * x 26 + (1092 : ℤ) * x 27 + (1551 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0074 x h
  have r2 := rank5_0125 x h
  have r3 := rank_115 x h
  have r4 := rank5_0360 x h
  have r5 := rank_133 x h
  have r6 := rank5_0622 x h
  have r7 := rank_148 x h
  have r8 := rank5_0862 x h
  have r9 := rank_180 x h
  have r10 := rank5_0951 x h
  have r11 := rank5_0960 x h
  linear_combination 13 * r0 + 31 * r1 + 15 * r2 + 15 * r3 + 5 * r4 + 75 * r5 + 5 * r6 + 22 * r7 + 20 * r8 + 5 * r9 + 21 * r10 + 5 * r11

theorem cut5_1186 (x : Coord) (h : Valid x) : (2385267 : ℤ) ≤ (-1859 : ℤ) * x 0 + (-1313 : ℤ) * x 1 + (-767 : ℤ) * x 2 + (-278 : ℤ) * x 3 + (80 : ℤ) * x 7 + (62 : ℤ) * x 21 + (161 : ℤ) * x 22 + (221 : ℤ) * x 25 + (743 : ℤ) * x 26 + (1202 : ℤ) * x 27 + (1748 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0182 x h
  have r2 := rank_104 x h
  have r3 := rank5_0233 x h
  have r4 := rank_127 x h
  have r5 := rank_144 x h
  have r6 := rank_148 x h
  have r7 := rank_181 x h
  have r8 := rank5_0893 x h
  have r9 := rank5_0894 x h
  linear_combination 13 * r0 + 33 * r1 + 32 * r2 + 24 * r3 + 87 * r4 + 8 * r5 + 19 * r6 + 24 * r7 + 8 * r8 + 25 * r9

theorem cut5_1187 (x : Coord) (h : Valid x) : (1446888 : ℤ) ≤ (-1143 : ℤ) * x 0 + (-811 : ℤ) * x 1 + (-479 : ℤ) * x 2 + (-179 : ℤ) * x 3 + (116 : ℤ) * x 7 + (53 : ℤ) * x 16 + (16 : ℤ) * x 21 + (166 : ℤ) * x 25 + (479 : ℤ) * x 26 + (725 : ℤ) * x 27 + (1057 : ℤ) * x 28 := by
  have r0 := rank5_0073 x h
  have r1 := rank5_0143 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_158 x h
  have r6 := rank5_0767 x h
  have r7 := rank5_0840 x h
  linear_combination 13 * r0 + 20 * r1 + 10 * r2 + 5 * r3 + 66 * r4 + 19 * r5 + 20 * r6 + 13 * r7

theorem cut5_1188 (x : Coord) (h : Valid x) : (1469326 : ℤ) ≤ (-1143 : ℤ) * x 0 + (-811 : ℤ) * x 1 + (-479 : ℤ) * x 2 + (-179 : ℤ) * x 3 + (116 : ℤ) * x 7 + (33 : ℤ) * x 16 + (-116 : ℤ) * x 21 + (166 : ℤ) * x 25 + (479 : ℤ) * x 26 + (811 : ℤ) * x 27 + (1123 : ℤ) * x 28 := by
  have r0 := rank5_0073 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank5_0811 x h
  have r6 := rank5_0840 x h
  linear_combination 13 * r0 + 30 * r1 + 5 * r2 + 66 * r3 + 19 * r4 + 20 * r5 + 13 * r6

theorem cut5_1189 (x : Coord) (h : Valid x) : (3960204 : ℤ) ≤ (-3000 : ℤ) * x 0 + (-2108 : ℤ) * x 1 + (-1216 : ℤ) * x 2 + (-409 : ℤ) * x 3 + (-387 : ℤ) * x 7 + (312 : ℤ) * x 12 + (106 : ℤ) * x 21 + (407 : ℤ) * x 25 + (1286 : ℤ) * x 26 + (2065 : ℤ) * x 27 + (2944 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0161 x h
  have r2 := rank5_0184 x h
  have r3 := rank5_0248 x h
  have r4 := rank_115 x h
  have r5 := rank5_0429 x h
  have r6 := rank5_0578 x h
  have r7 := rank5_0580 x h
  have r8 := rank_148 x h
  have r9 := rank5_0741 x h
  have r10 := rank5_0804 x h
  have r11 := rank_169 x h
  have r12 := rank_180 x h
  have r13 := rank_181 x h
  linear_combination 13 * r0 + 2 * r1 + 82 * r2 + 2 * r3 + 101 * r4 + 70 * r5 + 13 * r6 + 29 * r7 + 39 * r8 + 13 * r9 + 1 * r10 + 11 * r11 + 68 * r12 + 2 * r13

theorem cut5_1190 (x : Coord) (h : Valid x) : (3230293 : ℤ) ≤ (-2445 : ℤ) * x 0 + (-1715 : ℤ) * x 1 + (-985 : ℤ) * x 2 + (-326 : ℤ) * x 3 + (-328 : ℤ) * x 7 + (233 : ℤ) * x 12 + (94 : ℤ) * x 21 + (326 : ℤ) * x 25 + (1043 : ℤ) * x 26 + (1689 : ℤ) * x 27 + (2414 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank5_0184 x h
  have r4 := rank5_0188 x h
  have r5 := rank_115 x h
  have r6 := rank5_0429 x h
  have r7 := rank5_0580 x h
  have r8 := rank_148 x h
  have r9 := rank5_0741 x h
  have r10 := rank5_0804 x h
  have r11 := rank_169 x h
  have r12 := rank_180 x h
  have r13 := rank5_1055 x h
  linear_combination 13 * r0 + 3 * r1 + 8 * r2 + 44 * r3 + 15 * r4 + 83 * r5 + 58 * r6 + 22 * r7 + 39 * r8 + 13 * r9 + 4 * r10 + 5 * r11 + 56 * r12 + 2 * r13

theorem cut5_1191 (x : Coord) (h : Valid x) : (7301701 : ℤ) ≤ (-5394 : ℤ) * x 0 + (-3754 : ℤ) * x 1 + (-2114 : ℤ) * x 2 + (-729 : ℤ) * x 3 + (-559 : ℤ) * x 7 + (-374 : ℤ) * x 18 + (-206 : ℤ) * x 21 + (1009 : ℤ) * x 25 + (2463 : ℤ) * x 26 + (4009 : ℤ) * x 27 + (5649 : ℤ) * x 28 := by
  have r0 := rank5_0083 x h
  have r1 := rank5_0115 x h
  have r2 := rank5_0182 x h
  have r3 := rank5_0223 x h
  have r4 := rank5_0224 x h
  have r5 := rank_113 x h
  have r6 := rank5_0483 x h
  have r7 := rank_148 x h
  have r8 := rank_185 x h
  have r9 := rank5_1003 x h
  linear_combination 13 * r0 + 13 * r1 + 81 * r2 + 13 * r3 + 81 * r4 + 100 * r5 + 255 * r6 + 91 * r7 + 79 * r8 + 94 * r9

theorem cut5_1192 (x : Coord) (h : Valid x) : (4159471 : ℤ) ≤ (-3189 : ℤ) * x 0 + (-2263 : ℤ) * x 1 + (-1337 : ℤ) * x 2 + (-411 : ℤ) * x 3 + (177 : ℤ) * x 7 + (-260 : ℤ) * x 18 + (-114 : ℤ) * x 21 + (558 : ℤ) * x 25 + (1387 : ℤ) * x 26 + (2263 : ℤ) * x 27 + (3189 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0182 x h
  have r2 := rank5_0221 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_148 x h
  have r6 := rank_185 x h
  have r7 := rank5_1001 x h
  linear_combination 13 * r0 + 50 * r1 + 50 * r2 + 59 * r3 + 142 * r4 + 52 * r5 + 47 * r6 + 50 * r7

theorem cut5_1193 (x : Coord) (h : Valid x) : (1457774 : ℤ) ≤ (-1143 : ℤ) * x 0 + (-811 : ℤ) * x 1 + (-479 : ℤ) * x 2 + (-147 : ℤ) * x 3 + (116 : ℤ) * x 7 + (-58 : ℤ) * x 12 + (42 : ℤ) * x 21 + (179 : ℤ) * x 25 + (479 : ℤ) * x 26 + (745 : ℤ) * x 27 + (1077 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank5_0155 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_127 x h
  have r6 := rank_157 x h
  have r7 := rank5_0836 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0866 x h
  linear_combination 13 * r0 + 12 * r1 + 5 * r2 + 13 * r3 + 5 * r4 + 66 * r5 + 19 * r6 + 7 * r7 + 13 * r8 + 13 * r9

theorem cut5_1194 (x : Coord) (h : Valid x) : (1475132 : ℤ) ≤ (-1143 : ℤ) * x 0 + (-811 : ℤ) * x 1 + (-479 : ℤ) * x 2 + (-147 : ℤ) * x 3 + (116 : ℤ) * x 7 + (-58 : ℤ) * x 12 + (-90 : ℤ) * x 21 + (179 : ℤ) * x 25 + (479 : ℤ) * x 26 + (811 : ℤ) * x 27 + (1143 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank5_0155 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_157 x h
  have r7 := rank5_0836 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0866 x h
  linear_combination 13 * r0 + 12 * r1 + 5 * r2 + 13 * r3 + 5 * r4 + 66 * r5 + 19 * r6 + 7 * r7 + 13 * r8 + 13 * r9

theorem cut5_1195 (x : Coord) (h : Valid x) : (1458769 : ℤ) ≤ (-1143 : ℤ) * x 0 + (-811 : ℤ) * x 1 + (-479 : ℤ) * x 2 + (-147 : ℤ) * x 3 + (116 : ℤ) * x 7 + (-63 : ℤ) * x 12 + (47 : ℤ) * x 21 + (179 : ℤ) * x 25 + (479 : ℤ) * x 26 + (745 : ℤ) * x 27 + (1077 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank5_0155 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank_127 x h
  have r5 := rank_157 x h
  have r6 := rank5_0836 x h
  have r7 := rank5_0838 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0866 x h
  linear_combination 13 * r0 + 17 * r1 + 13 * r2 + 5 * r3 + 66 * r4 + 19 * r5 + 2 * r6 + 5 * r7 + 13 * r8 + 13 * r9

theorem cut5_1196 (x : Coord) (h : Valid x) : (1484568 : ℤ) ≤ (-1107 : ℤ) * x 0 + (-763 : ℤ) * x 1 + (-483 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-23 : ℤ) * x 7 + (-46 : ℤ) * x 12 + (-105 : ℤ) * x 21 + (185 : ℤ) * x 25 + (483 : ℤ) * x 26 + (827 : ℤ) * x 27 + (1171 : ℤ) * x 28 := by
  have r0 := rank5_0105 x h
  have r1 := rank5_0155 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_157 x h
  have r6 := rank5_0836 x h
  have r7 := rank5_0862 x h
  have r8 := rank5_0951 x h
  linear_combination 13 * r0 + 14 * r1 + 21 * r2 + 8 * r3 + 64 * r4 + 20 * r5 + 6 * r6 + 13 * r7 + 13 * r8

theorem cut5_1197 (x : Coord) (h : Valid x) : (1117146 : ℤ) ≤ (-907 : ℤ) * x 0 + (-633 : ℤ) * x 1 + (-359 : ℤ) * x 2 + (-85 : ℤ) * x 3 + (98 : ℤ) * x 7 + (-37 : ℤ) * x 21 + (-87 : ℤ) * x 23 + (146 : ℤ) * x 25 + (372 : ℤ) * x 26 + (609 : ℤ) * x 27 + (883 : ℤ) * x 28 := by
  have r0 := rank5_0121 x h
  have r1 := rank5_0138 x h
  have r2 := rank5_0252 x h
  have r3 := rank_127 x h
  have r4 := rank5_0540 x h
  have r5 := rank_148 x h
  have r6 := rank_157 x h
  have r7 := rank5_0837 x h
  linear_combination 13 * r0 + 31 * r1 + 2 * r2 + 24 * r3 + 31 * r4 + 4 * r5 + 17 * r6 + 15 * r7

theorem cut5_1198 (x : Coord) (h : Valid x) : (1123458 : ℤ) ≤ (-907 : ℤ) * x 0 + (-633 : ℤ) * x 1 + (-359 : ℤ) * x 2 + (-85 : ℤ) * x 3 + (98 : ℤ) * x 7 + (-85 : ℤ) * x 21 + (-87 : ℤ) * x 23 + (146 : ℤ) * x 25 + (372 : ℤ) * x 26 + (633 : ℤ) * x 27 + (907 : ℤ) * x 28 := by
  have r0 := rank5_0121 x h
  have r1 := rank5_0138 x h
  have r2 := rank5_0252 x h
  have r3 := rank_136 x h
  have r4 := rank5_0540 x h
  have r5 := rank_148 x h
  have r6 := rank_157 x h
  have r7 := rank5_0837 x h
  linear_combination 13 * r0 + 31 * r1 + 2 * r2 + 24 * r3 + 31 * r4 + 4 * r5 + 17 * r6 + 15 * r7

theorem cut5_1199 (x : Coord) (h : Valid x) : (321036 : ℤ) ≤ (-260 : ℤ) * x 0 + (-182 : ℤ) * x 1 + (-104 : ℤ) * x 2 + (-30 : ℤ) * x 3 + (28 : ℤ) * x 5 + (-6 : ℤ) * x 7 + (12 : ℤ) * x 21 + (30 : ℤ) * x 25 + (104 : ℤ) * x 26 + (175 : ℤ) * x 27 + (233 : ℤ) * x 28 := by
  have r0 := rank5_0128 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank5_0601 x h
  have r4 := rank5_0623 x h
  have r5 := rank5_0820 x h
  have r6 := rank5_0952 x h
  linear_combination 13 * r0 + 8 * r1 + 3 * r2 + 4 * r3 + 5 * r4 + 2 * r5 + 4 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
