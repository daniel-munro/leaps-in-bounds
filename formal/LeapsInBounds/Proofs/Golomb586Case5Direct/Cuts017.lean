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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0340 (x : Coord) (h : Valid x) : (421200 : ℤ) ≤ (-310 : ℤ) * x 0 + (-214 : ℤ) * x 1 + (-121 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (-46 : ℤ) * x 7 + (-12 : ℤ) * x 9 + (22 : ℤ) * x 21 + (55 : ℤ) * x 25 + (138 : ℤ) * x 26 + (217 : ℤ) * x 27 + (313 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0289 x h
  have r6 := rank_123 x h
  have r7 := rank5_0713 x h
  have r8 := rank5_0871 x h
  have r9 := rank_191 x h
  have r10 := rank5_1055 x h
  linear_combination 2 * r0 + 2 * r1 + 3 * r2 + 6 * r3 + 2 * r4 + 1 * r5 + 17 * r6 + 6 * r7 + 3 * r8 + 5 * r9 + 1 * r10

theorem cut5_0341 (x : Coord) (h : Valid x) : (167596 : ℤ) ≤ (-128 : ℤ) * x 0 + (-88 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-14 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-20 : ℤ) * x 7 + (4 : ℤ) * x 21 + (20 : ℤ) * x 25 + (54 : ℤ) * x 26 + (88 : ℤ) * x 27 + (128 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0437 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_198 x h
  have r7 := rank5_0957 x h
  linear_combination 2 * r0 + 4 * r1 + 2 * r2 + 1 * r3 + 5 * r4 + 2 * r5 + 3 * r6 + 1 * r7

theorem cut5_0342 (x : Coord) (h : Valid x) : (276991 : ℤ) ≤ (-206 : ℤ) * x 0 + (-142 : ℤ) * x 1 + (-88 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (3 : ℤ) * x 7 + (-17 : ℤ) * x 8 + (-25 : ℤ) * x 21 + (39 : ℤ) * x 25 + (90 : ℤ) * x 26 + (154 : ℤ) * x 27 + (218 : ℤ) * x 28 := by
  have r0 := rank5_0111 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_133 x h
  have r4 := rank5_0540 x h
  have r5 := rank5_0632 x h
  have r6 := rank5_0648 x h
  have r7 := rank_185 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  have r10 := rank5_0966 x h
  linear_combination 2 * r0 + 2 * r1 + 5 * r2 + 10 * r3 + 5 * r4 + 1 * r5 + 1 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10

theorem cut5_0343 (x : Coord) (h : Valid x) : (279621 : ℤ) ≤ (-216 : ℤ) * x 0 + (-152 : ℤ) * x 1 + (-88 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (23 : ℤ) * x 7 + (-17 : ℤ) * x 8 + (-25 : ℤ) * x 21 + (39 : ℤ) * x 25 + (90 : ℤ) * x 26 + (154 : ℤ) * x 27 + (218 : ℤ) * x 28 := by
  have r0 := rank5_0111 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_136 x h
  have r4 := rank5_0540 x h
  have r5 := rank5_0632 x h
  have r6 := rank5_0648 x h
  have r7 := rank_185 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  have r10 := rank5_0966 x h
  linear_combination 2 * r0 + 2 * r1 + 5 * r2 + 10 * r3 + 5 * r4 + 1 * r5 + 1 * r6 + 2 * r7 + 2 * r8 + 1 * r9 + 1 * r10

theorem cut5_0344 (x : Coord) (h : Valid x) : (80494 : ℤ) ≤ (-58 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-26 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-7 : ℤ) * x 5 + (1 : ℤ) * x 7 + (-7 : ℤ) * x 21 + (11 : ℤ) * x 25 + (28 : ℤ) * x 26 + (44 : ℤ) * x 27 + (62 : ℤ) * x 28 := by
  have r0 := rank5_0121 x h
  have r1 := rank_133 x h
  have r2 := rank_157 x h
  have r3 := rank5_0837 x h
  have r4 := rank_173 x h
  linear_combination 2 * r0 + 4 * r1 + 1 * r2 + 1 * r3 + 1 * r4

theorem cut5_0345 (x : Coord) (h : Valid x) : (81546 : ℤ) ≤ (-62 : ℤ) * x 0 + (-44 : ℤ) * x 1 + (-26 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-7 : ℤ) * x 5 + (9 : ℤ) * x 7 + (-7 : ℤ) * x 21 + (11 : ℤ) * x 25 + (28 : ℤ) * x 26 + (44 : ℤ) * x 27 + (62 : ℤ) * x 28 := by
  have r0 := rank5_0121 x h
  have r1 := rank_136 x h
  have r2 := rank_157 x h
  have r3 := rank5_0837 x h
  have r4 := rank_173 x h
  linear_combination 2 * r0 + 4 * r1 + 1 * r2 + 1 * r3 + 1 * r4

theorem cut5_0346 (x : Coord) (h : Valid x) : (448367 : ℤ) ≤ (-361 : ℤ) * x 0 + (-254 : ℤ) * x 1 + (-144 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (40 : ℤ) * x 5 + (-15 : ℤ) * x 7 + (21 : ℤ) * x 21 + (42 : ℤ) * x 25 + (141 : ℤ) * x 26 + (243 : ℤ) * x 27 + (329 : ℤ) * x 28 := by
  have r0 := rank5_0125 x h
  have r1 := rank5_0128 x h
  have r2 := rank_113 x h
  have r3 := rank_120 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank5_0952 x h
  linear_combination 2 * r0 + 17 * r1 + 12 * r2 + 3 * r3 + 6 * r4 + 7 * r5 + 8 * r6

theorem cut5_0347 (x : Coord) (h : Valid x) : (448754 : ℤ) ≤ (-364 : ℤ) * x 0 + (-254 : ℤ) * x 1 + (-144 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (40 : ℤ) * x 5 + (-12 : ℤ) * x 7 + (21 : ℤ) * x 21 + (42 : ℤ) * x 25 + (141 : ℤ) * x 26 + (243 : ℤ) * x 27 + (329 : ℤ) * x 28 := by
  have r0 := rank5_0125 x h
  have r1 := rank5_0128 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank5_0952 x h
  linear_combination 2 * r0 + 17 * r1 + 12 * r2 + 3 * r3 + 6 * r4 + 7 * r5 + 8 * r6

theorem cut5_0348 (x : Coord) (h : Valid x) : (449144 : ℤ) ≤ (-364 : ℤ) * x 0 + (-254 : ℤ) * x 1 + (-144 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (40 : ℤ) * x 5 + (-12 : ℤ) * x 7 + (18 : ℤ) * x 21 + (42 : ℤ) * x 25 + (144 : ℤ) * x 26 + (243 : ℤ) * x 27 + (329 : ℤ) * x 28 := by
  have r0 := rank5_0125 x h
  have r1 := rank5_0128 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank5_0952 x h
  linear_combination 2 * r0 + 17 * r1 + 12 * r2 + 3 * r3 + 6 * r4 + 7 * r5 + 8 * r6

theorem cut5_0349 (x : Coord) (h : Valid x) : (449933 : ℤ) ≤ (-364 : ℤ) * x 0 + (-254 : ℤ) * x 1 + (-144 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (40 : ℤ) * x 5 + (-12 : ℤ) * x 7 + (12 : ℤ) * x 21 + (42 : ℤ) * x 25 + (144 : ℤ) * x 26 + (246 : ℤ) * x 27 + (332 : ℤ) * x 28 := by
  have r0 := rank5_0125 x h
  have r1 := rank5_0128 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank5_0952 x h
  linear_combination 2 * r0 + 17 * r1 + 12 * r2 + 3 * r3 + 6 * r4 + 7 * r5 + 8 * r6

theorem cut5_0350 (x : Coord) (h : Valid x) : (1274490 : ℤ) ≤ (-962 : ℤ) * x 0 + (-662 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-122 : ℤ) * x 3 + (-78 : ℤ) * x 7 + (68 : ℤ) * x 21 + (-96 : ℤ) * x 23 + (136 : ℤ) * x 25 + (422 : ℤ) * x 26 + (694 : ℤ) * x 27 + (994 : ℤ) * x 28 := by
  have r0 := rank5_0135 x h
  have r1 := rank5_0137 x h
  have r2 := rank5_0138 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0367 x h
  have r6 := rank5_0651 x h
  have r7 := rank5_0666 x h
  have r8 := rank_148 x h
  have r9 := rank_159 x h
  have r10 := rank5_0771 x h
  have r11 := rank_198 x h
  have r12 := rank5_0951 x h
  have r13 := rank5_1048 x h
  linear_combination 2 * r0 + 11 * r1 + 25 * r2 + 6 * r3 + 42 * r4 + 2 * r5 + 6 * r6 + 13 * r7 + 1 * r8 + 2 * r9 + 28 * r10 + 6 * r11 + 4 * r12 + 2 * r13

theorem cut5_0351 (x : Coord) (h : Valid x) : (152202 : ℤ) ≤ (-114 : ℤ) * x 0 + (-80 : ℤ) * x 1 + (-51 : ℤ) * x 2 + (-18 : ℤ) * x 3 + (-12 : ℤ) * x 7 + (13 : ℤ) * x 12 + (10 : ℤ) * x 21 + (17 : ℤ) * x 25 + (45 : ℤ) * x 26 + (78 : ℤ) * x 27 + (112 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0160 x h
  have r2 := rank5_0194 x h
  have r3 := rank_115 x h
  have r4 := rank_121 x h
  have r5 := rank5_0580 x h
  have r6 := rank5_0755 x h
  have r7 := rank_181 x h
  linear_combination 2 * r0 + 1 * r1 + 1 * r2 + 5 * r3 + 1 * r4 + 1 * r5 + 5 * r6 + 1 * r7

theorem cut5_0352 (x : Coord) (h : Valid x) : (151945 : ℤ) ≤ (-112 : ℤ) * x 0 + (-78 : ℤ) * x 1 + (-45 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-10 : ℤ) * x 7 + (-13 : ℤ) * x 16 + (14 : ℤ) * x 21 + (18 : ℤ) * x 25 + (51 : ℤ) * x 26 + (79 : ℤ) * x 27 + (113 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0164 x h
  have r2 := rank5_0197 x h
  have r3 := rank5_0285 x h
  have r4 := rank_123 x h
  have r5 := rank5_0642 x h
  have r6 := rank5_0791 x h
  have r7 := rank_191 x h
  linear_combination 2 * r0 + 1 * r1 + 1 * r2 + 5 * r3 + 1 * r4 + 1 * r5 + 5 * r6 + 1 * r7

theorem cut5_0353 (x : Coord) (h : Valid x) : (152073 : ℤ) ≤ (-112 : ℤ) * x 0 + (-78 : ℤ) * x 1 + (-45 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-10 : ℤ) * x 7 + (-13 : ℤ) * x 16 + (13 : ℤ) * x 21 + (18 : ℤ) * x 25 + (51 : ℤ) * x 26 + (80 : ℤ) * x 27 + (113 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0164 x h
  have r2 := rank5_0197 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0458 x h
  have r5 := rank5_0642 x h
  have r6 := rank5_0791 x h
  have r7 := rank_191 x h
  linear_combination 2 * r0 + 1 * r1 + 1 * r2 + 5 * r3 + 1 * r4 + 1 * r5 + 5 * r6 + 1 * r7

theorem cut5_0354 (x : Coord) (h : Valid x) : (230577 : ℤ) ≤ (-175 : ℤ) * x 0 + (-125 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-25 : ℤ) * x 3 + (-8 : ℤ) * x 6 + (15 : ℤ) * x 7 + (-12 : ℤ) * x 21 + (30 : ℤ) * x 25 + (75 : ℤ) * x 26 + (125 : ℤ) * x 27 + (175 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0214 x h
  have r3 := rank_136 x h
  have r4 := rank_142 x h
  have r5 := rank_173 x h
  have r6 := rank_175 x h
  have r7 := rank_187 x h
  linear_combination 2 * r0 + 2 * r1 + 3 * r2 + 10 * r3 + 2 * r4 + 3 * r5 + 1 * r6 + 2 * r7

theorem cut5_0355 (x : Coord) (h : Valid x) : (369415 : ℤ) ≤ (-269 : ℤ) * x 0 + (-189 : ℤ) * x 1 + (-112 : ℤ) * x 2 + (-40 : ℤ) * x 3 + (-32 : ℤ) * x 7 + (-34 : ℤ) * x 19 + (36 : ℤ) * x 21 + (40 : ℤ) * x 25 + (120 : ℤ) * x 26 + (200 : ℤ) * x 27 + (280 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0852 x h
  have r6 := rank5_0863 x h
  have r7 := rank5_0875 x h
  have r8 := rank_180 x h
  have r9 := rank5_1051 x h
  linear_combination 2 * r0 + 2 * r1 + 6 * r2 + 12 * r3 + 2 * r4 + 2 * r5 + 6 * r6 + 3 * r7 + 3 * r8 + 2 * r9

theorem cut5_0356 (x : Coord) (h : Valid x) : (72456 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (5 : ℤ) * x 21 + (8 : ℤ) * x 25 + (23 : ℤ) * x 26 + (37 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_121 x h
  have r3 := rank_165 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 2 * r3 + 1 * r4

theorem cut5_0357 (x : Coord) (h : Valid x) : (72586 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (37 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_165 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 2 * r3 + 1 * r4

theorem cut5_0358 (x : Coord) (h : Valid x) : (72586 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (5 : ℤ) * x 9 + (2 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (38 : ℤ) * x 27 + (53 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_133 x h
  have r3 := rank_165 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 2 * r3 + 1 * r4

theorem cut5_0359 (x : Coord) (h : Valid x) : (72849 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (2 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (38 : ℤ) * x 27 + (53 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_136 x h
  have r3 := rank_165 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 2 * r3 + 1 * r4


end LeapsInBounds.Proofs.Golomb586Case5Direct
