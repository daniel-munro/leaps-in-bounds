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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0420 (x : Coord) (h : Valid x) : (444519 : ℤ) ≤ (-357 : ℤ) * x 0 + (-251 : ℤ) * x 1 + (-145 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (50 : ℤ) * x 6 + (-22 : ℤ) * x 7 + (17 : ℤ) * x 21 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (230 : ℤ) * x 27 + (331 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0299 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_175 x h
  linear_combination 3 * r0 + 21 * r1 + 5 * r2 + 3 * r3 + 2 * r4 + 12 * r5 + 4 * r6 + 3 * r7

theorem cut5_0421 (x : Coord) (h : Valid x) : (444775 : ℤ) ≤ (-357 : ℤ) * x 0 + (-251 : ℤ) * x 1 + (-145 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (50 : ℤ) * x 6 + (-22 : ℤ) * x 7 + (15 : ℤ) * x 21 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (232 : ℤ) * x 27 + (331 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0299 x h
  have r4 := rank5_0458 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_175 x h
  linear_combination 3 * r0 + 21 * r1 + 5 * r2 + 3 * r3 + 2 * r4 + 12 * r5 + 4 * r6 + 3 * r7

theorem cut5_0422 (x : Coord) (h : Valid x) : (445293 : ℤ) ≤ (-357 : ℤ) * x 0 + (-251 : ℤ) * x 1 + (-147 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (50 : ℤ) * x 6 + (-20 : ℤ) * x 7 + (13 : ℤ) * x 21 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (232 : ℤ) * x 27 + (333 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0299 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_175 x h
  linear_combination 3 * r0 + 21 * r1 + 5 * r2 + 3 * r3 + 2 * r4 + 12 * r5 + 4 * r6 + 3 * r7

theorem cut5_0423 (x : Coord) (h : Valid x) : (4263035 : ℤ) ≤ (-3299 : ℤ) * x 0 + (-2353 : ℤ) * x 1 + (-1407 : ℤ) * x 2 + (-494 : ℤ) * x 3 + (-78 : ℤ) * x 7 + (470 : ℤ) * x 12 + (-71 : ℤ) * x 21 + (461 : ℤ) * x 25 + (1407 : ℤ) * x 26 + (2320 : ℤ) * x 27 + (3044 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0160 x h
  have r2 := rank5_0161 x h
  have r3 := rank5_0162 x h
  have r4 := rank5_0184 x h
  have r5 := rank5_0248 x h
  have r6 := rank5_0485 x h
  have r7 := rank5_0606 x h
  have r8 := rank5_0659 x h
  have r9 := rank5_0789 x h
  have r10 := rank5_0822 x h
  have r11 := rank5_0857 x h
  linear_combination 3 * r0 + 36 * r1 + 15 * r2 + 12 * r3 + 21 * r4 + 113 * r5 + 86 * r6 + 84 * r7 + 12 * r8 + 33 * r9 + 25 * r10 + 33 * r11

theorem cut5_0424 (x : Coord) (h : Valid x) : (381955 : ℤ) ≤ (-303 : ℤ) * x 0 + (-213 : ℤ) * x 1 + (-123 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (32 : ℤ) * x 11 + (20 : ℤ) * x 21 + (33 : ℤ) * x 25 + (114 : ℤ) * x 26 + (204 : ℤ) * x 27 + (281 : ℤ) * x 28 := by
  have r0 := rank5_0077 x h
  have r1 := rank_098 x h
  have r2 := rank5_0247 x h
  have r3 := rank_121 x h
  have r4 := rank5_0621 x h
  have r5 := rank_148 x h
  have r6 := rank5_0869 x h
  have r7 := rank5_0889 x h
  linear_combination 3 * r0 + 8 * r1 + 10 * r2 + 9 * r3 + 3 * r4 + 4 * r5 + 3 * r6 + 5 * r7

theorem cut5_0425 (x : Coord) (h : Valid x) : (383125 : ℤ) ≤ (-303 : ℤ) * x 0 + (-213 : ℤ) * x 1 + (-123 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (32 : ℤ) * x 11 + (11 : ℤ) * x 21 + (33 : ℤ) * x 25 + (123 : ℤ) * x 26 + (204 : ℤ) * x 27 + (281 : ℤ) * x 28 := by
  have r0 := rank5_0077 x h
  have r1 := rank_098 x h
  have r2 := rank5_0247 x h
  have r3 := rank_127 x h
  have r4 := rank5_0621 x h
  have r5 := rank_148 x h
  have r6 := rank5_0869 x h
  have r7 := rank5_0889 x h
  linear_combination 3 * r0 + 8 * r1 + 10 * r2 + 9 * r3 + 3 * r4 + 4 * r5 + 3 * r6 + 5 * r7

theorem cut5_0426 (x : Coord) (h : Valid x) : (5091272 : ℤ) ≤ (-3743 : ℤ) * x 0 + (-2601 : ℤ) * x 1 + (-1643 : ℤ) * x 2 + (-559 : ℤ) * x 3 + (-376 : ℤ) * x 7 + (-142 : ℤ) * x 17 + (506 : ℤ) * x 21 + (571 : ℤ) * x 25 + (1643 : ℤ) * x 26 + (2601 : ℤ) * x 27 + (3743 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0393 x h
  have r6 := rank_118 x h
  have r7 := rank5_0796 x h
  have r8 := rank_177 x h
  have r9 := rank5_0951 x h
  have r10 := rank5_1055 x h
  linear_combination 3 * r0 + 123 * r1 + 19 * r2 + 149 * r3 + 4 * r4 + 4 * r5 + 54 * r6 + 184 * r7 + 15 * r8 + 12 * r9 + 4 * r10

theorem cut5_0427 (x : Coord) (h : Valid x) : (202334 : ℤ) ≤ (-148 : ℤ) * x 0 + (-102 : ℤ) * x 1 + (-56 : ℤ) * x 2 + (-21 : ℤ) * x 3 + (-18 : ℤ) * x 5 + (-11 : ℤ) * x 7 + (10 : ℤ) * x 21 + (28 : ℤ) * x 25 + (68 : ℤ) * x 26 + (102 : ℤ) * x 27 + (148 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0096 x h
  have r2 := rank5_0122 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank5_0771 x h
  have r6 := rank5_0951 x h
  linear_combination 3 * r0 + 1 * r1 + 1 * r2 + 5 * r3 + 4 * r4 + 7 * r5 + 2 * r6

theorem cut5_0428 (x : Coord) (h : Valid x) : (616511 : ℤ) ≤ (-456 : ℤ) * x 0 + (-312 : ℤ) * x 1 + (-168 : ℤ) * x 2 + (-49 : ℤ) * x 3 + (-53 : ℤ) * x 5 + (-39 : ℤ) * x 7 + (-8 : ℤ) * x 21 + (84 : ℤ) * x 25 + (208 : ℤ) * x 26 + (337 : ℤ) * x 27 + (456 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0096 x h
  have r2 := rank5_0122 x h
  have r3 := rank_113 x h
  have r4 := rank5_0458 x h
  have r5 := rank_148 x h
  have r6 := rank5_0951 x h
  linear_combination 3 * r0 + 1 * r1 + 15 * r2 + 5 * r3 + 25 * r4 + 7 * r5 + 16 * r6

theorem cut5_0429 (x : Coord) (h : Valid x) : (619736 : ℤ) ≤ (-456 : ℤ) * x 0 + (-312 : ℤ) * x 1 + (-168 : ℤ) * x 2 + (-49 : ℤ) * x 3 + (-53 : ℤ) * x 5 + (-39 : ℤ) * x 7 + (-33 : ℤ) * x 21 + (84 : ℤ) * x 25 + (208 : ℤ) * x 26 + (337 : ℤ) * x 27 + (481 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0096 x h
  have r2 := rank5_0122 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank5_0951 x h
  linear_combination 3 * r0 + 1 * r1 + 15 * r2 + 5 * r3 + 25 * r4 + 7 * r5 + 16 * r6

theorem cut5_0430 (x : Coord) (h : Valid x) : (139256 : ℤ) ≤ (-109 : ℤ) * x 0 + (-77 : ℤ) * x 1 + (-45 : ℤ) * x 2 + (-13 : ℤ) * x 3 + (-9 : ℤ) * x 5 + (15 : ℤ) * x 7 + (19 : ℤ) * x 25 + (45 : ℤ) * x 26 + (71 : ℤ) * x 27 + (103 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0138 x h
  have r2 := rank_127 x h
  have r3 := rank5_0540 x h
  have r4 := rank_157 x h
  have r5 := rank5_0837 x h
  have r6 := rank_173 x h
  linear_combination 3 * r0 + 1 * r1 + 6 * r2 + 1 * r3 + 2 * r4 + 2 * r5 + 1 * r6

theorem cut5_0431 (x : Coord) (h : Valid x) : (140834 : ℤ) ≤ (-109 : ℤ) * x 0 + (-77 : ℤ) * x 1 + (-45 : ℤ) * x 2 + (-13 : ℤ) * x 3 + (-9 : ℤ) * x 5 + (15 : ℤ) * x 7 + (-12 : ℤ) * x 21 + (19 : ℤ) * x 25 + (45 : ℤ) * x 26 + (77 : ℤ) * x 27 + (109 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0138 x h
  have r2 := rank_136 x h
  have r3 := rank5_0540 x h
  have r4 := rank_157 x h
  have r5 := rank5_0837 x h
  have r6 := rank_173 x h
  linear_combination 3 * r0 + 1 * r1 + 6 * r2 + 1 * r3 + 2 * r4 + 2 * r5 + 1 * r6

theorem cut5_0432 (x : Coord) (h : Valid x) : (252406 : ℤ) ≤ (-205 : ℤ) * x 0 + (-143 : ℤ) * x 1 + (-81 : ℤ) * x 2 + (-21 : ℤ) * x 3 + (24 : ℤ) * x 7 + (-9 : ℤ) * x 21 + (-16 : ℤ) * x 23 + (34 : ℤ) * x 25 + (81 : ℤ) * x 26 + (137 : ℤ) * x 27 + (199 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0138 x h
  have r2 := rank_127 x h
  have r3 := rank5_0540 x h
  have r4 := rank_157 x h
  have r5 := rank_158 x h
  have r6 := rank5_0837 x h
  linear_combination 3 * r0 + 7 * r1 + 6 * r2 + 7 * r3 + 3 * r4 + 2 * r5 + 3 * r6

theorem cut5_0433 (x : Coord) (h : Valid x) : (253984 : ℤ) ≤ (-205 : ℤ) * x 0 + (-143 : ℤ) * x 1 + (-81 : ℤ) * x 2 + (-21 : ℤ) * x 3 + (24 : ℤ) * x 7 + (-21 : ℤ) * x 21 + (-16 : ℤ) * x 23 + (34 : ℤ) * x 25 + (81 : ℤ) * x 26 + (143 : ℤ) * x 27 + (205 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0138 x h
  have r2 := rank_136 x h
  have r3 := rank5_0540 x h
  have r4 := rank_157 x h
  have r5 := rank_158 x h
  have r6 := rank5_0837 x h
  linear_combination 3 * r0 + 7 * r1 + 6 * r2 + 7 * r3 + 3 * r4 + 2 * r5 + 3 * r6

theorem cut5_0434 (x : Coord) (h : Valid x) : (872230 : ℤ) ≤ (-644 : ℤ) * x 0 + (-448 : ℤ) * x 1 + (-255 : ℤ) * x 2 + (-89 : ℤ) * x 3 + (-94 : ℤ) * x 7 + (-15 : ℤ) * x 19 + (42 : ℤ) * x 21 + (120 : ℤ) * x 25 + (285 : ℤ) * x 26 + (451 : ℤ) * x 27 + (647 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_123 x h
  have r6 := rank5_0713 x h
  have r7 := rank5_0871 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  have r10 := rank5_1055 x h
  linear_combination 3 * r0 + 16 * r1 + 7 * r2 + 9 * r3 + 1 * r4 + 30 * r5 + 9 * r6 + 3 * r7 + 13 * r8 + 6 * r9 + 1 * r10

theorem cut5_0435 (x : Coord) (h : Valid x) : (254158 : ℤ) ≤ (-205 : ℤ) * x 0 + (-143 : ℤ) * x 1 + (-81 : ℤ) * x 2 + (-21 : ℤ) * x 3 + (24 : ℤ) * x 7 + (-21 : ℤ) * x 21 + (-19 : ℤ) * x 23 + (34 : ℤ) * x 25 + (84 : ℤ) * x 26 + (143 : ℤ) * x 27 + (205 : ℤ) * x 28 := by
  have r0 := rank5_0121 x h
  have r1 := rank5_0138 x h
  have r2 := rank_136 x h
  have r3 := rank5_0540 x h
  have r4 := rank_157 x h
  have r5 := rank_158 x h
  have r6 := rank5_0837 x h
  linear_combination 3 * r0 + 7 * r1 + 6 * r2 + 7 * r3 + 3 * r4 + 2 * r5 + 3 * r6

theorem cut5_0436 (x : Coord) (h : Valid x) : (108824 : ℤ) ≤ (-88 : ℤ) * x 0 + (-62 : ℤ) * x 1 + (-36 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (9 : ℤ) * x 5 + (1 : ℤ) * x 7 + (3 : ℤ) * x 21 + (11 : ℤ) * x 25 + (36 : ℤ) * x 26 + (58 : ℤ) * x 27 + (79 : ℤ) * x 28 := by
  have r0 := rank5_0128 x h
  have r1 := rank5_0156 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0601 x h
  have r5 := rank_158 x h
  have r6 := rank5_0820 x h
  linear_combination 3 * r0 + 1 * r1 + 2 * r2 + 2 * r3 + 2 * r4 + 1 * r5 + 2 * r6

theorem cut5_0437 (x : Coord) (h : Valid x) : (190890 : ℤ) ≤ (-138 : ℤ) * x 0 + (-96 : ℤ) * x 1 + (-61 : ℤ) * x 2 + (-21 : ℤ) * x 3 + (-15 : ℤ) * x 7 + (-14 : ℤ) * x 19 + (12 : ℤ) * x 21 + (22 : ℤ) * x 25 + (63 : ℤ) * x 26 + (103 : ℤ) * x 27 + (145 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_107 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_171 x h
  have r6 := rank5_0871 x h
  have r7 := rank_191 x h
  linear_combination 3 * r0 + 1 * r1 + 1 * r2 + 6 * r3 + 2 * r4 + 6 * r5 + 1 * r6 + 1 * r7

theorem cut5_0438 (x : Coord) (h : Valid x) : (145092 : ℤ) ≤ (-105 : ℤ) * x 0 + (-73 : ℤ) * x 1 + (-46 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (-10 : ℤ) * x 19 + (6 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (80 : ℤ) * x 27 + (110 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0458 x h
  have r4 := rank_171 x h
  have r5 := rank_189 x h
  linear_combination 3 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 1 * r5

theorem cut5_0439 (x : Coord) (h : Valid x) : (145350 : ℤ) ≤ (-110 : ℤ) * x 0 + (-78 : ℤ) * x 1 + (-46 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (10 : ℤ) * x 9 + (4 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (75 : ℤ) * x 27 + (107 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_165 x h
  have r5 := rank_189 x h
  linear_combination 3 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 1 * r5


end LeapsInBounds.Proofs.Golomb586Case5Direct
