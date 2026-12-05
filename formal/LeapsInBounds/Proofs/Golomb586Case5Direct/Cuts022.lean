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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank132
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0440 (x : Coord) (h : Valid x) : (145350 : ℤ) ≤ (-105 : ℤ) * x 0 + (-73 : ℤ) * x 1 + (-46 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (-10 : ℤ) * x 19 + (4 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (80 : ℤ) * x 27 + (112 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_171 x h
  have r5 := rank_189 x h
  linear_combination 3 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 1 * r5

theorem cut5_0441 (x : Coord) (h : Valid x) : (145610 : ℤ) ≤ (-110 : ℤ) * x 0 + (-78 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (-9 : ℤ) * x 7 + (10 : ℤ) * x 9 + (4 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (75 : ℤ) * x 27 + (107 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_165 x h
  have r5 := rank_189 x h
  linear_combination 3 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 1 * r5

theorem cut5_0442 (x : Coord) (h : Valid x) : (145610 : ℤ) ≤ (-105 : ℤ) * x 0 + (-73 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (-9 : ℤ) * x 7 + (-10 : ℤ) * x 19 + (4 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (80 : ℤ) * x 27 + (112 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_171 x h
  have r5 := rank_189 x h
  linear_combination 3 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 1 * r5

theorem cut5_0443 (x : Coord) (h : Valid x) : (145350 : ℤ) ≤ (-112 : ℤ) * x 0 + (-80 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (10 : ℤ) * x 9 + (11 : ℤ) * x 21 + (16 : ℤ) * x 25 + (46 : ℤ) * x 26 + (73 : ℤ) * x 27 + (105 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_165 x h
  have r5 := rank_176 x h
  linear_combination 3 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 1 * r5

theorem cut5_0444 (x : Coord) (h : Valid x) : (142690 : ℤ) ≤ (-107 : ℤ) * x 0 + (-75 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-5 : ℤ) * x 7 + (11 : ℤ) * x 21 + (13 : ℤ) * x 22 + (16 : ℤ) * x 25 + (42 : ℤ) * x 26 + (69 : ℤ) * x 27 + (101 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_106 x h
  have r2 := rank5_0232 x h
  have r3 := rank_121 x h
  have r4 := rank5_0796 x h
  have r5 := rank_181 x h
  linear_combination 3 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 1 * r5

theorem cut5_0445 (x : Coord) (h : Valid x) : (142950 : ℤ) ≤ (-107 : ℤ) * x 0 + (-75 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-5 : ℤ) * x 7 + (9 : ℤ) * x 21 + (13 : ℤ) * x 22 + (16 : ℤ) * x 25 + (44 : ℤ) * x 26 + (69 : ℤ) * x 27 + (101 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_106 x h
  have r2 := rank5_0232 x h
  have r3 := rank_127 x h
  have r4 := rank5_0796 x h
  have r5 := rank_181 x h
  linear_combination 3 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 1 * r5

theorem cut5_0446 (x : Coord) (h : Valid x) : (151878 : ℤ) ≤ (-113 : ℤ) * x 0 + (-79 : ℤ) * x 1 + (-46 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (-13 : ℤ) * x 16 + (14 : ℤ) * x 21 + (18 : ℤ) * x 25 + (51 : ℤ) * x 26 + (79 : ℤ) * x 27 + (112 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0196 x h
  have r2 := rank5_0285 x h
  have r3 := rank5_0435 x h
  have r4 := rank5_0615 x h
  have r5 := rank5_0791 x h
  have r6 := rank_191 x h
  linear_combination 3 * r0 + 1 * r1 + 5 * r2 + 1 * r3 + 1 * r4 + 5 * r5 + 1 * r6

theorem cut5_0447 (x : Coord) (h : Valid x) : (257332 : ℤ) ≤ (-195 : ℤ) * x 0 + (-139 : ℤ) * x 1 + (-83 : ℤ) * x 2 + (-28 : ℤ) * x 3 + (-23 : ℤ) * x 7 + (20 : ℤ) * x 9 + (23 : ℤ) * x 21 + (28 : ℤ) * x 25 + (83 : ℤ) * x 26 + (129 : ℤ) * x 27 + (185 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0289 x h
  have r4 := rank_118 x h
  have r5 := rank_165 x h
  have r6 := rank5_0806 x h
  have r7 := rank5_1055 x h
  linear_combination 3 * r0 + 4 * r1 + 8 * r2 + 1 * r3 + 1 * r4 + 7 * r5 + 3 * r6 + 1 * r7

theorem cut5_0448 (x : Coord) (h : Valid x) : (257459 : ℤ) ≤ (-195 : ℤ) * x 0 + (-139 : ℤ) * x 1 + (-84 : ℤ) * x 2 + (-28 : ℤ) * x 3 + (-22 : ℤ) * x 7 + (20 : ℤ) * x 9 + (23 : ℤ) * x 21 + (28 : ℤ) * x 25 + (83 : ℤ) * x 26 + (129 : ℤ) * x 27 + (185 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0289 x h
  have r4 := rank_119 x h
  have r5 := rank_165 x h
  have r6 := rank5_0806 x h
  have r7 := rank5_1055 x h
  linear_combination 3 * r0 + 4 * r1 + 8 * r2 + 1 * r3 + 1 * r4 + 7 * r5 + 3 * r6 + 1 * r7

theorem cut5_0449 (x : Coord) (h : Valid x) : (477075 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (22 : ℤ) * x 7 + (-27 : ℤ) * x 21 + (19 : ℤ) * x 22 + (52 : ℤ) * x 25 + (153 : ℤ) * x 26 + (257 : ℤ) * x 27 + (361 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0182 x h
  have r2 := rank_104 x h
  have r3 := rank5_0232 x h
  have r4 := rank_136 x h
  have r5 := rank_142 x h
  have r6 := rank_173 x h
  have r7 := rank_178 x h
  linear_combination 3 * r0 + 5 * r1 + 5 * r2 + 3 * r3 + 19 * r4 + 5 * r5 + 7 * r6 + 5 * r7

theorem cut5_0450 (x : Coord) (h : Valid x) : (345240 : ℤ) ≤ (-259 : ℤ) * x 0 + (-185 : ℤ) * x 1 + (-111 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (-22 : ℤ) * x 4 + (27 : ℤ) * x 7 + (-17 : ℤ) * x 21 + (49 : ℤ) * x 25 + (111 : ℤ) * x 26 + (185 : ℤ) * x 27 + (259 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0192 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_138 x h
  have r5 := rank_154 x h
  have r6 := rank5_0917 x h
  have r7 := rank_194 x h
  linear_combination 3 * r0 + 5 * r1 + 3 * r2 + 9 * r3 + 5 * r4 + 5 * r5 + 2 * r6 + 5 * r7

theorem cut5_0451 (x : Coord) (h : Valid x) : (751777 : ℤ) ≤ (-567 : ℤ) * x 0 + (-405 : ℤ) * x 1 + (-243 : ℤ) * x 2 + (-92 : ℤ) * x 3 + (-52 : ℤ) * x 4 + (67 : ℤ) * x 7 + (29 : ℤ) * x 21 + (112 : ℤ) * x 25 + (243 : ℤ) * x 26 + (373 : ℤ) * x 27 + (535 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0172 x h
  have r2 := rank5_0190 x h
  have r3 := rank5_0222 x h
  have r4 := rank_113 x h
  have r5 := rank_127 x h
  have r6 := rank5_0443 x h
  have r7 := rank_154 x h
  have r8 := rank_194 x h
  have r9 := rank5_0921 x h
  linear_combination 3 * r0 + 6 * r1 + 5 * r2 + 5 * r3 + 4 * r4 + 22 * r5 + 10 * r6 + 10 * r7 + 5 * r8 + 11 * r9

theorem cut5_0452 (x : Coord) (h : Valid x) : (1241156 : ℤ) ≤ (-910 : ℤ) * x 0 + (-638 : ℤ) * x 1 + (-366 : ℤ) * x 2 + (-136 : ℤ) * x 3 + (-15 : ℤ) * x 4 + (-116 : ℤ) * x 7 + (63 : ℤ) * x 21 + (162 : ℤ) * x 25 + (408 : ℤ) * x 26 + (638 : ℤ) * x 27 + (910 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_123 x h
  have r6 := rank_144 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  have r9 := rank5_1055 x h
  linear_combination 3 * r0 + 11 * r1 + 20 * r2 + 9 * r3 + 5 * r4 + 42 * r5 + 15 * r6 + 11 * r7 + 15 * r8 + 5 * r9

theorem cut5_0453 (x : Coord) (h : Valid x) : (1597294 : ℤ) ≤ (-1188 : ℤ) * x 0 + (-842 : ℤ) * x 1 + (-519 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-103 : ℤ) * x 7 + (96 : ℤ) * x 20 + (103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (487 : ℤ) * x 26 + (810 : ℤ) * x 27 + (1156 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0198 x h
  have r3 := rank_113 x h
  have r4 := rank_124 x h
  have r5 := rank5_0563 x h
  have r6 := rank_180 x h
  have r7 := rank5_1057 x h
  linear_combination 3 * r0 + 19 * r1 + 17 * r2 + 43 * r3 + 23 * r4 + 32 * r5 + 19 * r6 + 17 * r7

theorem cut5_0454 (x : Coord) (h : Valid x) : (1227946 : ℤ) ≤ (-895 : ℤ) * x 0 + (-623 : ℤ) * x 1 + (-351 : ℤ) * x 2 + (-136 : ℤ) * x 3 + (-116 : ℤ) * x 7 + (-45 : ℤ) * x 8 + (48 : ℤ) * x 21 + (162 : ℤ) * x 25 + (408 : ℤ) * x 26 + (638 : ℤ) * x 27 + (910 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank_123 x h
  have r6 := rank5_0641 x h
  have r7 := rank5_0648 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  have r10 := rank5_1055 x h
  linear_combination 3 * r0 + 21 * r1 + 10 * r2 + 9 * r3 + 5 * r4 + 42 * r5 + 5 * r6 + 10 * r7 + 21 * r8 + 5 * r9 + 5 * r10

theorem cut5_0455 (x : Coord) (h : Valid x) : (1253849 : ℤ) ≤ (-910 : ℤ) * x 0 + (-680 : ℤ) * x 1 + (-408 : ℤ) * x 2 + (-147 : ℤ) * x 3 + (-41 : ℤ) * x 4 + (-6 : ℤ) * x 7 + (116 : ℤ) * x 21 + (162 : ℤ) * x 25 + (366 : ℤ) * x 26 + (638 : ℤ) * x 27 + (910 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_120 x h
  have r6 := rank_144 x h
  have r7 := rank_194 x h
  have r8 := rank5_0921 x h
  have r9 := rank5_1055 x h
  linear_combination 3 * r0 + 26 * r1 + 5 * r2 + 9 * r3 + 5 * r4 + 42 * r5 + 15 * r6 + 15 * r7 + 11 * r8 + 5 * r9

theorem cut5_0456 (x : Coord) (h : Valid x) : (1667799 : ℤ) ≤ (-1210 : ℤ) * x 0 + (-905 : ℤ) * x 1 + (-543 : ℤ) * x 2 + (-197 : ℤ) * x 3 + (-66 : ℤ) * x 4 + (9 : ℤ) * x 7 + (151 : ℤ) * x 21 + (217 : ℤ) * x 25 + (486 : ℤ) * x 26 + (848 : ℤ) * x 27 + (1210 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank5_0195 x h
  have r3 := rank_113 x h
  have r4 := rank5_0286 x h
  have r5 := rank_120 x h
  have r6 := rank_144 x h
  have r7 := rank_194 x h
  have r8 := rank5_0921 x h
  have r9 := rank5_1055 x h
  linear_combination 3 * r0 + 36 * r1 + 5 * r2 + 14 * r3 + 5 * r4 + 57 * r5 + 20 * r6 + 20 * r7 + 16 * r8 + 5 * r9

theorem cut5_0457 (x : Coord) (h : Valid x) : (1675152 : ℤ) ≤ (-1267 : ℤ) * x 0 + (-905 : ℤ) * x 1 + (-543 : ℤ) * x 2 + (-197 : ℤ) * x 3 + (-66 : ℤ) * x 4 + (66 : ℤ) * x 7 + (151 : ℤ) * x 21 + (217 : ℤ) * x 25 + (486 : ℤ) * x 26 + (848 : ℤ) * x 27 + (1210 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank5_0195 x h
  have r3 := rank_113 x h
  have r4 := rank5_0286 x h
  have r5 := rank_121 x h
  have r6 := rank_144 x h
  have r7 := rank_194 x h
  have r8 := rank5_0921 x h
  have r9 := rank5_1055 x h
  linear_combination 3 * r0 + 36 * r1 + 5 * r2 + 14 * r3 + 5 * r4 + 57 * r5 + 20 * r6 + 20 * r7 + 16 * r8 + 5 * r9

theorem cut5_0458 (x : Coord) (h : Valid x) : (2044227 : ℤ) ≤ (-1485 : ℤ) * x 0 + (-1033 : ℤ) * x 1 + (-581 : ℤ) * x 2 + (-226 : ℤ) * x 3 + (-181 : ℤ) * x 7 + (-80 : ℤ) * x 8 + (-4 : ℤ) * x 21 + (272 : ℤ) * x 25 + (678 : ℤ) * x 26 + (1130 : ℤ) * x 27 + (1510 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_107 x h
  have r3 := rank5_0194 x h
  have r4 := rank_113 x h
  have r5 := rank5_0458 x h
  have r6 := rank5_0641 x h
  have r7 := rank5_0648 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  have r10 := rank5_1055 x h
  linear_combination 3 * r0 + 41 * r1 + 5 * r2 + 5 * r3 + 24 * r4 + 72 * r5 + 5 * r6 + 20 * r7 + 41 * r8 + 5 * r9 + 5 * r10

theorem cut5_0459 (x : Coord) (h : Valid x) : (2057440 : ℤ) ≤ (-1582 : ℤ) * x 0 + (-1130 : ℤ) * x 1 + (-678 : ℤ) * x 2 + (-272 : ℤ) * x 3 + (76 : ℤ) * x 7 + (50 : ℤ) * x 20 + (186 : ℤ) * x 21 + (226 : ℤ) * x 25 + (606 : ℤ) * x 26 + (1033 : ℤ) * x 27 + (1485 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_107 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank_121 x h
  have r6 := rank5_0580 x h
  have r7 := rank5_0593 x h
  have r8 := rank_176 x h
  have r9 := rank_181 x h
  have r10 := rank5_1055 x h
  linear_combination 3 * r0 + 41 * r1 + 10 * r2 + 19 * r3 + 5 * r4 + 72 * r5 + 5 * r6 + 20 * r7 + 41 * r8 + 5 * r9 + 5 * r10


end LeapsInBounds.Proofs.Golomb586Case5Direct
