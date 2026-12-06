/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank101
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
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

theorem cut5_1200 (x : Coord) (h : Valid x) : (619448 : ℤ) ≤ (-454 : ℤ) * x 0 + (-318 : ℤ) * x 1 + (-203 : ℤ) * x 2 + (-68 : ℤ) * x 3 + (-28 : ℤ) * x 7 + (-47 : ℤ) * x 19 + (48 : ℤ) * x 21 + (68 : ℤ) * x 25 + (198 : ℤ) * x 26 + (334 : ℤ) * x 27 + (470 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank_121 x h
  have r6 := rank5_0852 x h
  have r7 := rank_171 x h
  have r8 := rank_180 x h
  have r9 := rank5_1051 x h
  linear_combination 13 * r0 + 1 * r1 + 3 * r2 + 18 * r3 + 1 * r4 + 6 * r5 + 1 * r6 + 21 * r7 + 3 * r8 + 1 * r9

theorem cut5_1201 (x : Coord) (h : Valid x) : (467776 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (27 : ℤ) * x 7 + (5 : ℤ) * x 13 + (30 : ℤ) * x 21 + (52 : ℤ) * x 25 + (137 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank5_0388 x h
  have r3 := rank_121 x h
  have r4 := rank_142 x h
  have r5 := rank_173 x h
  have r6 := rank_174 x h
  linear_combination 13 * r0 + 3 * r1 + 5 * r2 + 14 * r3 + 5 * r4 + 7 * r5 + 5 * r6

theorem cut5_1202 (x : Coord) (h : Valid x) : (468421 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (27 : ℤ) * x 7 + (5 : ℤ) * x 18 + (30 : ℤ) * x 21 + (52 : ℤ) * x 25 + (137 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_121 x h
  have r3 := rank_142 x h
  have r4 := rank_173 x h
  have r5 := rank_174 x h
  linear_combination 13 * r0 + 3 * r1 + 19 * r2 + 5 * r3 + 7 * r4 + 5 * r5

theorem cut5_1203 (x : Coord) (h : Valid x) : (472918 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (27 : ℤ) * x 7 + (30 : ℤ) * x 21 + (12 : ℤ) * x 24 + (52 : ℤ) * x 25 + (137 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_121 x h
  have r3 := rank_146 x h
  have r4 := rank_174 x h
  have r5 := rank5_0888 x h
  linear_combination 13 * r0 + 3 * r1 + 19 * r2 + 5 * r3 + 5 * r4 + 7 * r5

theorem cut5_1204 (x : Coord) (h : Valid x) : (469201 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (27 : ℤ) * x 7 + (30 : ℤ) * x 21 + (5 : ℤ) * x 24 + (52 : ℤ) * x 25 + (137 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_121 x h
  have r3 := rank_146 x h
  have r4 := rank_173 x h
  have r5 := rank_174 x h
  linear_combination 13 * r0 + 3 * r1 + 19 * r2 + 5 * r3 + 7 * r4 + 5 * r5

theorem cut5_1205 (x : Coord) (h : Valid x) : (469466 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (27 : ℤ) * x 7 + (15 : ℤ) * x 20 + (11 : ℤ) * x 21 + (57 : ℤ) * x 25 + (151 : ℤ) * x 26 + (236 : ℤ) * x 27 + (340 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank5_0563 x h
  have r4 := rank_173 x h
  have r5 := rank_186 x h
  linear_combination 13 * r0 + 3 * r1 + 19 * r2 + 5 * r3 + 7 * r4 + 5 * r5

theorem cut5_1206 (x : Coord) (h : Valid x) : (472771 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-62 : ℤ) * x 3 + (27 : ℤ) * x 7 + (10 : ℤ) * x 18 + (11 : ℤ) * x 21 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_141 x h
  have r4 := rank_173 x h
  have r5 := rank_174 x h
  have r6 := rank_181 x h
  linear_combination 13 * r0 + 3 * r1 + 19 * r2 + 5 * r3 + 2 * r4 + 5 * r5 + 5 * r6

theorem cut5_1207 (x : Coord) (h : Valid x) : (470837 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (27 : ℤ) * x 7 + (11 : ℤ) * x 21 + (24 : ℤ) * x 24 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (234 : ℤ) * x 27 + (333 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank5_0453 x h
  have r3 := rank_146 x h
  have r4 := rank_165 x h
  have r5 := rank5_0827 x h
  linear_combination 13 * r0 + 3 * r1 + 19 * r2 + 5 * r3 + 7 * r4 + 5 * r5

theorem cut5_1208 (x : Coord) (h : Valid x) : (469214 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-62 : ℤ) * x 3 + (9 : ℤ) * x 7 + (40 : ℤ) * x 12 + (9 : ℤ) * x 21 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (244 : ℤ) * x 27 + (332 : ℤ) * x 28 := by
  have r0 := rank5_0160 x h
  have r1 := rank_115 x h
  have r2 := rank_127 x h
  have r3 := rank5_0580 x h
  have r4 := rank5_0606 x h
  have r5 := rank5_0789 x h
  have r6 := rank5_0823 x h
  have r7 := rank5_0855 x h
  linear_combination 13 * r0 + 6 * r1 + 12 * r2 + 3 * r3 + 7 * r4 + 1 * r5 + 9 * r6 + 1 * r7

theorem cut5_1209 (x : Coord) (h : Valid x) : (604723 : ℤ) ≤ (-455 : ℤ) * x 0 + (-325 : ℤ) * x 1 + (-195 : ℤ) * x 2 + (-73 : ℤ) * x 3 + (12 : ℤ) * x 7 + (-38 : ℤ) * x 21 + (64 : ℤ) * x 24 + (65 : ℤ) * x 25 + (195 : ℤ) * x 26 + (317 : ℤ) * x 27 + (433 : ℤ) * x 28 := by
  have r0 := rank5_0204 x h
  have r1 := rank5_0327 x h
  have r2 := rank_139 x h
  have r3 := rank5_0600 x h
  have r4 := rank5_0622 x h
  have r5 := rank_165 x h
  have r6 := rank5_0809 x h
  have r7 := rank5_0833 x h
  linear_combination 13 * r0 + 10 * r1 + 20 * r2 + 2 * r3 + 6 * r4 + 1 * r5 + 5 * r6 + 8 * r7

theorem cut5_1210 (x : Coord) (h : Valid x) : (2560782 : ℤ) ≤ (-2323 : ℤ) * x 0 + (-1565 : ℤ) * x 1 + (-807 : ℤ) * x 2 + (-108 : ℤ) * x 3 + (396 : ℤ) * x 4 + (6 : ℤ) * x 7 + (69 : ℤ) * x 21 + (49 : ℤ) * x 25 + (741 : ℤ) * x 26 + (1418 : ℤ) * x 27 + (2124 : ℤ) * x 28 := by
  have r0 := rank5_0008 x h
  have r1 := rank5_0009 x h
  have r2 := rank5_0071 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank5_0453 x h
  have r6 := rank5_0622 x h
  have r7 := rank_165 x h
  have r8 := rank5_0888 x h
  linear_combination 14 * r0 + 52 * r1 + 33 * r2 + 70 * r3 + 51 * r4 + 54 * r5 + 52 * r6 + 27 * r7 + 26 * r8

theorem cut5_1211 (x : Coord) (h : Valid x) : (3611574 : ℤ) ≤ (-2755 : ℤ) * x 0 + (-1955 : ℤ) * x 1 + (-1158 : ℤ) * x 2 + (-358 : ℤ) * x 3 + (141 : ℤ) * x 7 + (-343 : ℤ) * x 15 + (191 : ℤ) * x 21 + (503 : ℤ) * x 25 + (1158 : ℤ) * x 26 + (1888 : ℤ) * x 27 + (2688 : ℤ) * x 28 := by
  have r0 := rank5_0032 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0179 x h
  have r4 := rank5_0216 x h
  have r5 := rank5_0261 x h
  have r6 := rank5_0277 x h
  have r7 := rank5_0450 x h
  have r8 := rank5_0502 x h
  have r9 := rank5_0633 x h
  have r10 := rank5_0730 x h
  have r11 := rank_187 x h
  have r12 := rank_191 x h
  linear_combination 14 * r0 + 5 * r1 + 43 * r2 + 21 * r3 + 18 * r4 + 35 * r5 + 6 * r6 + 70 * r7 + 58 * r8 + 3 * r9 + 42 * r10 + 3 * r11 + 82 * r12

theorem cut5_1212 (x : Coord) (h : Valid x) : (1581700 : ℤ) ≤ (-1188 : ℤ) * x 0 + (-820 : ℤ) * x 1 + (-453 : ℤ) * x 2 + (-142 : ℤ) * x 3 + (-108 : ℤ) * x 7 + (-93 : ℤ) * x 13 + (46 : ℤ) * x 21 + (180 : ℤ) * x 25 + (511 : ℤ) * x 26 + (878 : ℤ) * x 27 + (1189 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank5_0170 x h
  have r3 := rank_113 x h
  have r4 := rank5_0458 x h
  have r5 := rank5_0649 x h
  have r6 := rank_148 x h
  have r7 := rank5_0675 x h
  have r8 := rank5_0936 x h
  have r9 := rank5_0978 x h
  have r10 := rank5_1013 x h
  linear_combination 14 * r0 + 25 * r1 + 14 * r2 + 17 * r3 + 57 * r4 + 1 * r5 + 16 * r6 + 2 * r7 + 14 * r8 + 23 * r9 + 1 * r10

theorem cut5_1213 (x : Coord) (h : Valid x) : (1525058 : ℤ) ≤ (-1190 : ℤ) * x 0 + (-838 : ℤ) * x 1 + (-486 : ℤ) * x 2 + (-161 : ℤ) * x 3 + (95 : ℤ) * x 7 + (-86 : ℤ) * x 13 + (78 : ℤ) * x 21 + (190 : ℤ) * x 25 + (486 : ℤ) * x 26 + (780 : ℤ) * x 27 + (1132 : ℤ) * x 28 := by
  have r0 := rank5_0039 x h
  have r1 := rank5_0152 x h
  have r2 := rank5_0153 x h
  have r3 := rank5_0170 x h
  have r4 := rank_100 x h
  have r5 := rank_113 x h
  have r6 := rank_127 x h
  have r7 := rank_158 x h
  have r8 := rank5_0710 x h
  have r9 := rank5_0936 x h
  have r10 := rank5_0978 x h
  linear_combination 14 * r0 + 14 * r1 + 9 * r2 + 6 * r3 + 8 * r4 + 11 * r5 + 58 * r6 + 13 * r7 + 14 * r8 + 14 * r9 + 15 * r10

theorem cut5_1214 (x : Coord) (h : Valid x) : (8259004 : ℤ) ≤ (-6091 : ℤ) * x 0 + (-4233 : ℤ) * x 1 + (-2689 : ℤ) * x 2 + (-831 : ℤ) * x 3 + (-219 : ℤ) * x 7 + (-504 : ℤ) * x 17 + (-196 : ℤ) * x 21 + (1122 : ℤ) * x 25 + (2689 : ℤ) * x 26 + (4547 : ℤ) * x 27 + (6405 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0112 x h
  have r2 := rank_100 x h
  have r3 := rank5_0213 x h
  have r4 := rank5_0224 x h
  have r5 := rank5_0299 x h
  have r6 := rank_133 x h
  have r7 := rank5_0637 x h
  have r8 := rank5_0639 x h
  have r9 := rank_185 x h
  have r10 := rank_189 x h
  have r11 := rank_196 x h
  have r12 := rank5_0947 x h
  linear_combination 14 * r0 + 14 * r1 + 145 * r2 + 68 * r3 + 7 * r4 + 75 * r5 + 307 * r6 + 7 * r7 + 90 * r8 + 90 * r9 + 14 * r10 + 90 * r11 + 8 * r12

theorem cut5_1215 (x : Coord) (h : Valid x) : (642675 : ℤ) ≤ (-502 : ℤ) * x 0 + (-356 : ℤ) * x 1 + (-210 : ℤ) * x 2 + (-84 : ℤ) * x 3 + (48 : ℤ) * x 7 + (-4 : ℤ) * x 21 + (53 : ℤ) * x 23 + (70 : ℤ) * x 25 + (210 : ℤ) * x 26 + (324 : ℤ) * x 27 + (451 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0125 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0623 x h
  have r5 := rank_158 x h
  have r6 := rank5_0820 x h
  linear_combination 14 * r0 + 3 * r1 + 2 * r2 + 29 * r3 + 3 * r4 + 6 * r5 + 16 * r6

theorem cut5_1216 (x : Coord) (h : Valid x) : (938322 : ℤ) ≤ (-769 : ℤ) * x 0 + (-531 : ℤ) * x 1 + (-293 : ℤ) * x 2 + (-55 : ℤ) * x 3 + (51 : ℤ) * x 7 + (-19 : ℤ) * x 21 + (-64 : ℤ) * x 24 + (87 : ℤ) * x 25 + (293 : ℤ) * x 26 + (531 : ℤ) * x 27 + (769 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_095 x h
  have r2 := rank_097 x h
  have r3 := rank5_0192 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_138 x h
  have r7 := rank_154 x h
  have r8 := rank_194 x h
  linear_combination 14 * r0 + 2 * r1 + 7 * r2 + 15 * r3 + 19 * r4 + 13 * r5 + 17 * r6 + 17 * r7 + 15 * r8

theorem cut5_1217 (x : Coord) (h : Valid x) : (1618610 : ℤ) ≤ (-1302 : ℤ) * x 0 + (-914 : ℤ) * x 1 + (-526 : ℤ) * x 2 + (-184 : ℤ) * x 3 + (56 : ℤ) * x 4 + (97 : ℤ) * x 7 + (35 : ℤ) * x 21 + (138 : ℤ) * x 25 + (526 : ℤ) * x 26 + (848 : ℤ) * x 27 + (1226 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0453 x h
  have r5 := rank_147 x h
  have r6 := rank_167 x h
  have r7 := rank_174 x h
  linear_combination 14 * r0 + 45 * r1 + 13 * r2 + 33 * r3 + 33 * r4 + 23 * r5 + 10 * r6 + 23 * r7

theorem cut5_1218 (x : Coord) (h : Valid x) : (1641764 : ℤ) ≤ (-1302 : ℤ) * x 0 + (-914 : ℤ) * x 1 + (-526 : ℤ) * x 2 + (-138 : ℤ) * x 3 + (97 : ℤ) * x 7 + (-97 : ℤ) * x 21 + (-56 : ℤ) * x 24 + (194 : ℤ) * x 25 + (526 : ℤ) * x 26 + (914 : ℤ) * x 27 + (1302 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_138 x h
  have r5 := rank_154 x h
  have r6 := rank_185 x h
  have r7 := rank5_0917 x h
  linear_combination 14 * r0 + 45 * r1 + 13 * r2 + 43 * r3 + 23 * r4 + 23 * r5 + 23 * r6 + 10 * r7

theorem cut5_1219 (x : Coord) (h : Valid x) : (3509996 : ℤ) ≤ (-2627 : ℤ) * x 0 + (-1823 : ℤ) * x 1 + (-1136 : ℤ) * x 2 + (-369 : ℤ) * x 3 + (115 : ℤ) * x 5 + (-210 : ℤ) * x 7 + (-153 : ℤ) * x 21 + (383 : ℤ) * x 25 + (1136 : ℤ) * x 26 + (1940 : ℤ) * x 27 + (2744 : ℤ) * x 28 := by
  have r0 := rank5_0074 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_115 x h
  have r5 := rank5_0360 x h
  have r6 := rank_133 x h
  have r7 := rank_148 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0870 x h
  have r10 := rank_191 x h
  have r11 := rank5_0949 x h
  have r12 := rank5_0957 x h
  have r13 := rank5_0960 x h
  linear_combination 14 * r0 + 28 * r1 + 41 * r2 + 28 * r3 + 31 * r4 + 14 * r5 + 117 * r6 + 47 * r7 + 31 * r8 + 14 * r9 + 14 * r10 + 9 * r11 + 5 * r12 + 9 * r13


end LeapsInBounds.Proofs.Golomb586Case5Direct
