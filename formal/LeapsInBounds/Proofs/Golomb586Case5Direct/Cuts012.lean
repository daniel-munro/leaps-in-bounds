/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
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

theorem cut5_0240 (x : Coord) (h : Valid x) : (474278 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-36 : ℤ) * x 15 + (42 : ℤ) * x 21 + (57 : ℤ) * x 25 + (156 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank5_0450 x h
  have r4 := rank5_0451 x h
  have r5 := rank_142 x h
  have r6 := rank_175 x h
  have r7 := rank_187 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 17 * r3 + 2 * r4 + 5 * r5 + 7 * r6 + 5 * r7

theorem cut5_0241 (x : Coord) (h : Valid x) : (471546 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-17 : ℤ) * x 10 + (42 : ℤ) * x 21 + (57 : ℤ) * x 25 + (137 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_142 x h
  have r5 := rank_175 x h
  have r6 := rank_187 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 7 * r5 + 5 * r6

theorem cut5_0242 (x : Coord) (h : Valid x) : (474016 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-17 : ℤ) * x 10 + (23 : ℤ) * x 21 + (57 : ℤ) * x 25 + (156 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_142 x h
  have r5 := rank_175 x h
  have r6 := rank_187 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 7 * r5 + 5 * r6

theorem cut5_0243 (x : Coord) (h : Valid x) : (479013 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-17 : ℤ) * x 10 + (-15 : ℤ) * x 21 + (57 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_142 x h
  have r5 := rank_175 x h
  have r6 := rank_187 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 7 * r5 + 5 * r6

theorem cut5_0244 (x : Coord) (h : Valid x) : (478208 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (-47 : ℤ) * x 7 + (-15 : ℤ) * x 21 + (29 : ℤ) * x 24 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (255 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0201 x h
  have r2 := rank_113 x h
  have r3 := rank5_0438 x h
  have r4 := rank5_0458 x h
  have r5 := rank_146 x h
  have r6 := rank5_0949 x h
  have r7 := rank5_0957 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 5 * r3 + 14 * r4 + 5 * r5 + 7 * r6 + 5 * r7

theorem cut5_0245 (x : Coord) (h : Valid x) : (481289 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (-47 : ℤ) * x 7 + (-39 : ℤ) * x 21 + (29 : ℤ) * x 24 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0201 x h
  have r2 := rank_113 x h
  have r3 := rank5_0477 x h
  have r4 := rank5_0483 x h
  have r5 := rank_146 x h
  have r6 := rank5_0949 x h
  have r7 := rank5_0957 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 5 * r3 + 14 * r4 + 5 * r5 + 7 * r6 + 5 * r7

theorem cut5_0246 (x : Coord) (h : Valid x) : (2649705 : ℤ) ≤ (-2030 : ℤ) * x 0 + (-1450 : ℤ) * x 1 + (-870 : ℤ) * x 2 + (-290 : ℤ) * x 3 + (-19 : ℤ) * x 7 + (134 : ℤ) * x 20 + (229 : ℤ) * x 21 + (290 : ℤ) * x 25 + (761 : ℤ) * x 26 + (1341 : ℤ) * x 27 + (1904 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_102 x h
  have r3 := rank5_0197 x h
  have r4 := rank5_0246 x h
  have r5 := rank_113 x h
  have r6 := rank_121 x h
  have r7 := rank5_0560 x h
  have r8 := rank5_0563 x h
  have r9 := rank_180 x h
  have r10 := rank5_1055 x h
  linear_combination 1 * r0 + 29 * r1 + 17 * r2 + 17 * r3 + 17 * r4 + 37 * r5 + 70 * r6 + 17 * r7 + 22 * r8 + 46 * r9 + 17 * r10

theorem cut5_0247 (x : Coord) (h : Valid x) : (344013 : ℤ) ≤ (-259 : ℤ) * x 0 + (-185 : ℤ) * x 1 + (-111 : ℤ) * x 2 + (-39 : ℤ) * x 3 + (-25 : ℤ) * x 4 + (30 : ℤ) * x 7 + (3 : ℤ) * x 21 + (49 : ℤ) * x 25 + (111 : ℤ) * x 26 + (176 : ℤ) * x 27 + (250 : ℤ) * x 28 := by
  have r0 := rank5_0157 x h
  have r1 := rank5_0172 x h
  have r2 := rank5_0192 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_138 x h
  have r6 := rank_154 x h
  have r7 := rank_194 x h
  have r8 := rank5_0921 x h
  linear_combination 1 * r0 + 2 * r1 + 5 * r2 + 3 * r3 + 9 * r4 + 5 * r5 + 5 * r6 + 5 * r7 + 2 * r8

theorem cut5_0248 (x : Coord) (h : Valid x) : (346380 : ℤ) ≤ (-259 : ℤ) * x 0 + (-185 : ℤ) * x 1 + (-111 : ℤ) * x 2 + (-39 : ℤ) * x 3 + (-25 : ℤ) * x 4 + (30 : ℤ) * x 7 + (-15 : ℤ) * x 21 + (49 : ℤ) * x 25 + (111 : ℤ) * x 26 + (185 : ℤ) * x 27 + (259 : ℤ) * x 28 := by
  have r0 := rank5_0157 x h
  have r1 := rank5_0172 x h
  have r2 := rank5_0192 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank_154 x h
  have r7 := rank_194 x h
  have r8 := rank5_0921 x h
  linear_combination 1 * r0 + 2 * r1 + 5 * r2 + 3 * r3 + 9 * r4 + 5 * r5 + 5 * r6 + 5 * r7 + 2 * r8

theorem cut5_0249 (x : Coord) (h : Valid x) : (358859 : ℤ) ≤ (-264 : ℤ) * x 0 + (-186 : ℤ) * x 1 + (-117 : ℤ) * x 2 + (-39 : ℤ) * x 3 + (-27 : ℤ) * x 4 + (12 : ℤ) * x 7 + (13 : ℤ) * x 21 + (51 : ℤ) * x 25 + (117 : ℤ) * x 26 + (181 : ℤ) * x 27 + (259 : ℤ) * x 28 := by
  have r0 := rank5_0157 x h
  have r1 := rank5_0192 x h
  have r2 := rank_113 x h
  have r3 := rank_124 x h
  have r4 := rank5_0443 x h
  have r5 := rank5_0594 x h
  have r6 := rank_154 x h
  have r7 := rank_194 x h
  linear_combination 1 * r0 + 7 * r1 + 5 * r2 + 7 * r3 + 5 * r4 + 2 * r5 + 5 * r6 + 7 * r7

theorem cut5_0250 (x : Coord) (h : Valid x) : (36223 : ℤ) ≤ (-26 : ℤ) * x 0 + (-18 : ℤ) * x 1 + (-10 : ℤ) * x 2 + (-4 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (-3 : ℤ) * x 21 + (6 : ℤ) * x 25 + (12 : ℤ) * x 26 + (20 : ℤ) * x 27 + (28 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank5_0483 x h
  have r2 := rank5_0525 x h
  have r3 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3

theorem cut5_0251 (x : Coord) (h : Valid x) : (36484 : ℤ) ≤ (-26 : ℤ) * x 0 + (-18 : ℤ) * x 1 + (-12 : ℤ) * x 2 + (-4 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (-3 : ℤ) * x 21 + (6 : ℤ) * x 25 + (12 : ℤ) * x 26 + (20 : ℤ) * x 27 + (28 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_133 x h
  have r2 := rank5_0526 x h
  have r3 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3

theorem cut5_0252 (x : Coord) (h : Valid x) : (36749 : ℤ) ≤ (-27 : ℤ) * x 0 + (-19 : ℤ) * x 1 + (-12 : ℤ) * x 2 + (-4 : ℤ) * x 3 + (-1 : ℤ) * x 8 + (-3 : ℤ) * x 21 + (6 : ℤ) * x 25 + (12 : ℤ) * x 26 + (20 : ℤ) * x 27 + (28 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_133 x h
  have r2 := rank5_0527 x h
  have r3 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3

theorem cut5_0253 (x : Coord) (h : Valid x) : (1315125 : ℤ) ≤ (-980 : ℤ) * x 0 + (-692 : ℤ) * x 1 + (-432 : ℤ) * x 2 + (-144 : ℤ) * x 3 + (-101 : ℤ) * x 7 + (48 : ℤ) * x 11 + (128 : ℤ) * x 21 + (144 : ℤ) * x 25 + (404 : ℤ) * x 26 + (687 : ℤ) * x 27 + (938 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_101 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0269 x h
  have r4 := rank5_0290 x h
  have r5 := rank_119 x h
  have r6 := rank_142 x h
  have r7 := rank_168 x h
  have r8 := rank_175 x h
  have r9 := rank5_1028 x h
  have r10 := rank5_1039 x h
  linear_combination 1 * r0 + 31 * r1 + 16 * r2 + 3 * r3 + 13 * r4 + 28 * r5 + 21 * r6 + 13 * r7 + 5 * r8 + 5 * r9 + 8 * r10

theorem cut5_0254 (x : Coord) (h : Valid x) : (44888 : ℤ) ≤ (-35 : ℤ) * x 0 + (-25 : ℤ) * x 1 + (-15 : ℤ) * x 2 + (-5 : ℤ) * x 3 + (4 : ℤ) * x 12 + (1 : ℤ) * x 21 + (5 : ℤ) * x 25 + (15 : ℤ) * x 26 + (24 : ℤ) * x 27 + (31 : ℤ) * x 28 := by
  have r0 := rank5_0161 x h
  have r1 := rank5_0248 x h
  have r2 := rank_127 x h
  have r3 := rank5_0606 x h
  have r4 := rank5_0822 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 1 * r4

theorem cut5_0255 (x : Coord) (h : Valid x) : (83475 : ℤ) ≤ (-63 : ℤ) * x 0 + (-45 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-4 : ℤ) * x 4 + (5 : ℤ) * x 7 + (4 : ℤ) * x 21 + (11 : ℤ) * x 25 + (27 : ℤ) * x 26 + (42 : ℤ) * x 27 + (60 : ℤ) * x 28 := by
  have r0 := rank_100 x h
  have r1 := rank5_0192 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_144 x h
  have r5 := rank_194 x h
  have r6 := rank5_0921 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 1 * r5 + 1 * r6

theorem cut5_0256 (x : Coord) (h : Valid x) : (83560 : ℤ) ≤ (-63 : ℤ) * x 0 + (-45 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-5 : ℤ) * x 4 + (6 : ℤ) * x 7 + (4 : ℤ) * x 21 + (11 : ℤ) * x 25 + (27 : ℤ) * x 26 + (42 : ℤ) * x 27 + (60 : ℤ) * x 28 := by
  have r0 := rank5_0172 x h
  have r1 := rank5_0192 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_144 x h
  have r5 := rank_194 x h
  have r6 := rank5_0921 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 1 * r5 + 1 * r6

theorem cut5_0257 (x : Coord) (h : Valid x) : (81129 : ℤ) ≤ (-60 : ℤ) * x 0 + (-42 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-7 : ℤ) * x 7 + (3 : ℤ) * x 18 + (7 : ℤ) * x 21 + (9 : ℤ) * x 25 + (24 : ℤ) * x 26 + (42 : ℤ) * x 27 + (59 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_102 x h
  have r2 := rank5_0246 x h
  have r3 := rank_118 x h
  have r4 := rank_142 x h
  have r5 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0258 (x : Coord) (h : Valid x) : (81510 : ℤ) ≤ (-60 : ℤ) * x 0 + (-42 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (3 : ℤ) * x 18 + (7 : ℤ) * x 21 + (9 : ℤ) * x 25 + (24 : ℤ) * x 26 + (42 : ℤ) * x 27 + (59 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_102 x h
  have r2 := rank5_0246 x h
  have r3 := rank_119 x h
  have r4 := rank_142 x h
  have r5 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0259 (x : Coord) (h : Valid x) : (81894 : ℤ) ≤ (-60 : ℤ) * x 0 + (-45 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (3 : ℤ) * x 18 + (7 : ℤ) * x 21 + (9 : ℤ) * x 25 + (24 : ℤ) * x 26 + (42 : ℤ) * x 27 + (59 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_102 x h
  have r2 := rank5_0246 x h
  have r3 := rank_120 x h
  have r4 := rank_142 x h
  have r5 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5


end LeapsInBounds.Proofs.Golomb586Case5Direct
