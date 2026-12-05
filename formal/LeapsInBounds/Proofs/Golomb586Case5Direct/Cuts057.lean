/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank085
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank086
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank113
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank125
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1140 (x : Coord) (h : Valid x) : (1695831 : ℤ) ≤ (-1272 : ℤ) * x 0 + (-884 : ℤ) * x 1 + (-542 : ℤ) * x 2 + (-172 : ℤ) * x 3 + (-42 : ℤ) * x 7 + (-28 : ℤ) * x 21 + (-134 : ℤ) * x 23 + (230 : ℤ) * x 25 + (560 : ℤ) * x 26 + (948 : ℤ) * x 27 + (1336 : ℤ) * x 28 := by
  have r0 := rank5_0137 x h
  have r1 := rank5_0138 x h
  have r2 := rank5_0252 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank5_0627 x h
  have r6 := rank_157 x h
  have r7 := rank5_0837 x h
  have r8 := rank5_0905 x h
  have r9 := rank_189 x h
  linear_combination 11 * r0 + 43 * r1 + 21 * r2 + 7 * r3 + 35 * r4 + 18 * r5 + 22 * r6 + 1 * r7 + 18 * r8 + 18 * r9

theorem cut5_1141 (x : Coord) (h : Valid x) : (400446 : ℤ) ≤ (-303 : ℤ) * x 0 + (-215 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-11 : ℤ) * x 15 + (-29 : ℤ) * x 21 + (55 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0261 x h
  have r2 := rank5_0478 x h
  have r3 := rank_136 x h
  have r4 := rank5_0692 x h
  have r5 := rank_173 x h
  have r6 := rank_185 x h
  have r7 := rank_189 x h
  linear_combination 11 * r0 + 1 * r1 + 5 * r2 + 13 * r3 + 5 * r4 + 3 * r5 + 5 * r6 + 1 * r7

theorem cut5_1142 (x : Coord) (h : Valid x) : (401751 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (29 : ℤ) * x 7 + (-11 : ℤ) * x 15 + (-29 : ℤ) * x 21 + (55 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0261 x h
  have r2 := rank5_0479 x h
  have r3 := rank_136 x h
  have r4 := rank5_0692 x h
  have r5 := rank_173 x h
  have r6 := rank_185 x h
  have r7 := rank_189 x h
  linear_combination 11 * r0 + 1 * r1 + 5 * r2 + 13 * r3 + 5 * r4 + 3 * r5 + 5 * r6 + 1 * r7

theorem cut5_1143 (x : Coord) (h : Valid x) : (403813 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (29 : ℤ) * x 7 + (-24 : ℤ) * x 15 + (-19 : ℤ) * x 21 + (58 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0261 x h
  have r2 := rank5_0479 x h
  have r3 := rank5_0502 x h
  have r4 := rank5_0687 x h
  have r5 := rank5_0692 x h
  have r6 := rank_185 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 11 * r0 + 1 * r1 + 8 * r2 + 10 * r3 + 3 * r4 + 2 * r5 + 5 * r6 + 1 * r7 + 3 * r8

theorem cut5_1144 (x : Coord) (h : Valid x) : (406095 : ℤ) ≤ (-303 : ℤ) * x 0 + (-215 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-24 : ℤ) * x 4 + (29 : ℤ) * x 7 + (-29 : ℤ) * x 21 + (58 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_136 x h
  have r3 := rank_138 x h
  have r4 := rank_154 x h
  have r5 := rank5_0910 x h
  have r6 := rank5_0917 x h
  linear_combination 11 * r0 + 1 * r1 + 3 * r2 + 15 * r3 + 5 * r4 + 5 * r5 + 4 * r6

theorem cut5_1145 (x : Coord) (h : Valid x) : (399476 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-54 : ℤ) * x 3 + (29 : ℤ) * x 7 + (7 : ℤ) * x 21 + (14 : ℤ) * x 24 + (44 : ℤ) * x 25 + (132 : ℤ) * x 26 + (202 : ℤ) * x 27 + (286 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank5_0453 x h
  have r4 := rank_147 x h
  have r5 := rank_167 x h
  have r6 := rank_174 x h
  linear_combination 11 * r0 + 1 * r1 + 9 * r2 + 9 * r3 + 5 * r4 + 4 * r5 + 5 * r6

theorem cut5_1146 (x : Coord) (h : Valid x) : (400977 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-10 : ℤ) * x 4 + (29 : ℤ) * x 7 + (-3 : ℤ) * x 21 + (54 : ℤ) * x 25 + (132 : ℤ) * x 26 + (207 : ℤ) * x 27 + (295 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_138 x h
  have r4 := rank_154 x h
  have r5 := rank_173 x h
  have r6 := rank_185 x h
  linear_combination 11 * r0 + 1 * r1 + 13 * r2 + 5 * r3 + 5 * r4 + 4 * r5 + 5 * r6

theorem cut5_1147 (x : Coord) (h : Valid x) : (400977 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-54 : ℤ) * x 3 + (29 : ℤ) * x 7 + (-3 : ℤ) * x 21 + (10 : ℤ) * x 24 + (44 : ℤ) * x 25 + (132 : ℤ) * x 26 + (207 : ℤ) * x 27 + (295 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_139 x h
  have r4 := rank_147 x h
  have r5 := rank_173 x h
  have r6 := rank_174 x h
  linear_combination 11 * r0 + 1 * r1 + 13 * r2 + 5 * r3 + 5 * r4 + 4 * r5 + 5 * r6

theorem cut5_1148 (x : Coord) (h : Valid x) : (400086 : ℤ) ≤ (-290 : ℤ) * x 0 + (-202 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-14 : ℤ) * x 4 + (-20 : ℤ) * x 7 + (-29 : ℤ) * x 21 + (58 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank5_0483 x h
  have r3 := rank_137 x h
  have r4 := rank_154 x h
  have r5 := rank_185 x h
  have r6 := rank5_0917 x h
  linear_combination 11 * r0 + 1 * r1 + 13 * r2 + 5 * r3 + 5 * r4 + 5 * r5 + 4 * r6

theorem cut5_1149 (x : Coord) (h : Valid x) : (404446 : ℤ) ≤ (-290 : ℤ) * x 0 + (-202 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-19 : ℤ) * x 4 + (-7 : ℤ) * x 7 + (-29 : ℤ) * x 21 + (58 : ℤ) * x 25 + (137 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_133 x h
  have r3 := rank_137 x h
  have r4 := rank_154 x h
  have r5 := rank5_0917 x h
  have r6 := rank5_1002 x h
  linear_combination 11 * r0 + 1 * r1 + 13 * r2 + 5 * r3 + 5 * r4 + 4 * r5 + 5 * r6

theorem cut5_1150 (x : Coord) (h : Valid x) : (401776 : ℤ) ≤ (-290 : ℤ) * x 0 + (-202 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-14 : ℤ) * x 4 + (-7 : ℤ) * x 7 + (-29 : ℤ) * x 21 + (58 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_133 x h
  have r3 := rank_137 x h
  have r4 := rank_154 x h
  have r5 := rank_185 x h
  have r6 := rank5_0917 x h
  linear_combination 11 * r0 + 1 * r1 + 13 * r2 + 5 * r3 + 5 * r4 + 5 * r5 + 4 * r6

theorem cut5_1151 (x : Coord) (h : Valid x) : (404396 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-10 : ℤ) * x 4 + (29 : ℤ) * x 7 + (-29 : ℤ) * x 21 + (54 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_136 x h
  have r3 := rank_138 x h
  have r4 := rank_154 x h
  have r5 := rank_173 x h
  have r6 := rank_185 x h
  linear_combination 11 * r0 + 1 * r1 + 13 * r2 + 5 * r3 + 5 * r4 + 4 * r5 + 5 * r6

theorem cut5_1152 (x : Coord) (h : Valid x) : (406520 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-14 : ℤ) * x 4 + (29 : ℤ) * x 7 + (-29 : ℤ) * x 21 + (58 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_136 x h
  have r3 := rank_138 x h
  have r4 := rank_154 x h
  have r5 := rank_185 x h
  have r6 := rank5_0917 x h
  linear_combination 11 * r0 + 1 * r1 + 13 * r2 + 5 * r3 + 5 * r4 + 5 * r5 + 4 * r6

theorem cut5_1153 (x : Coord) (h : Valid x) : (404396 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-54 : ℤ) * x 3 + (29 : ℤ) * x 7 + (-29 : ℤ) * x 21 + (10 : ℤ) * x 24 + (44 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_136 x h
  have r3 := rank_139 x h
  have r4 := rank_147 x h
  have r5 := rank_173 x h
  have r6 := rank_174 x h
  linear_combination 11 * r0 + 1 * r1 + 13 * r2 + 5 * r3 + 5 * r4 + 4 * r5 + 5 * r6

theorem cut5_1154 (x : Coord) (h : Valid x) : (399079 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-54 : ℤ) * x 3 + (29 : ℤ) * x 7 + (7 : ℤ) * x 21 + (23 : ℤ) * x 24 + (44 : ℤ) * x 25 + (132 : ℤ) * x 26 + (198 : ℤ) * x 27 + (281 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank5_0453 x h
  have r3 := rank_147 x h
  have r4 := rank_165 x h
  have r5 := rank5_0827 x h
  linear_combination 11 * r0 + 1 * r1 + 18 * r2 + 5 * r3 + 4 * r4 + 5 * r5

theorem cut5_1155 (x : Coord) (h : Valid x) : (403849 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-54 : ℤ) * x 3 + (29 : ℤ) * x 7 + (-29 : ℤ) * x 21 + (23 : ℤ) * x 24 + (44 : ℤ) * x 25 + (132 : ℤ) * x 26 + (216 : ℤ) * x 27 + (299 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_139 x h
  have r3 := rank_147 x h
  have r4 := rank_165 x h
  have r5 := rank5_0827 x h
  linear_combination 11 * r0 + 1 * r1 + 18 * r2 + 5 * r3 + 4 * r4 + 5 * r5

theorem cut5_1156 (x : Coord) (h : Valid x) : (399917 : ℤ) ≤ (-304 : ℤ) * x 0 + (-216 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (25 : ℤ) * x 7 + (-17 : ℤ) * x 16 + (-28 : ℤ) * x 21 + (56 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0285 x h
  have r2 := rank5_0476 x h
  have r3 := rank_136 x h
  have r4 := rank5_0691 x h
  have r5 := rank5_0858 x h
  have r6 := rank5_0908 x h
  have r7 := rank5_0914 x h
  linear_combination 11 * r0 + 1 * r1 + 2 * r2 + 16 * r3 + 5 * r4 + 2 * r5 + 5 * r6 + 2 * r7

theorem cut5_1157 (x : Coord) (h : Valid x) : (404505 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-10 : ℤ) * x 4 + (29 : ℤ) * x 7 + (-30 : ℤ) * x 21 + (55 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0348 x h
  have r2 := rank_136 x h
  have r3 := rank_138 x h
  have r4 := rank_154 x h
  have r5 := rank_173 x h
  have r6 := rank_185 x h
  linear_combination 11 * r0 + 1 * r1 + 13 * r2 + 5 * r3 + 5 * r4 + 4 * r5 + 5 * r6

theorem cut5_1158 (x : Coord) (h : Valid x) : (479887 : ℤ) ≤ (-355 : ℤ) * x 0 + (-247 : ℤ) * x 1 + (-140 : ℤ) * x 2 + (-54 : ℤ) * x 3 + (-34 : ℤ) * x 7 + (-36 : ℤ) * x 16 + (44 : ℤ) * x 21 + (56 : ℤ) * x 25 + (162 : ℤ) * x 26 + (248 : ℤ) * x 27 + (356 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0197 x h
  have r2 := rank5_0285 x h
  have r3 := rank5_0434 x h
  have r4 := rank_123 x h
  have r5 := rank5_0642 x h
  have r6 := rank5_0791 x h
  have r7 := rank_177 x h
  have r8 := rank_191 x h
  linear_combination 11 * r0 + 2 * r1 + 15 * r2 + 1 * r3 + 4 * r4 + 1 * r5 + 17 * r6 + 1 * r7 + 2 * r8

theorem cut5_1159 (x : Coord) (h : Valid x) : (1561551 : ℤ) ≤ (-1172 : ℤ) * x 0 + (-812 : ℤ) * x 1 + (-452 : ℤ) * x 2 + (-169 : ℤ) * x 3 + (-171 : ℤ) * x 7 + (76 : ℤ) * x 15 + (47 : ℤ) * x 21 + (176 : ℤ) * x 25 + (504 : ℤ) * x 26 + (812 : ℤ) * x 27 + (1161 : ℤ) * x 28 := by
  have r0 := rank5_0027 x h
  have r1 := rank5_0145 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank_123 x h
  have r6 := rank5_0619 x h
  have r7 := rank5_0671 x h
  have r8 := rank5_0880 x h
  have r9 := rank5_0925 x h
  have r10 := rank5_0957 x h
  have r11 := rank5_0960 x h
  linear_combination 12 * r0 + 16 * r1 + 23 * r2 + 6 * r3 + 12 * r4 + 52 * r5 + 11 * r6 + 11 * r7 + 5 * r8 + 7 * r9 + 11 * r10 + 14 * r11


end LeapsInBounds.Proofs.Golomb586Case5Direct
