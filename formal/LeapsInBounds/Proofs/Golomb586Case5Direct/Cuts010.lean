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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank086
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank113
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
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

theorem cut5_0200 (x : Coord) (h : Valid x) : (229263 : ℤ) ≤ (-169 : ℤ) * x 0 + (-117 : ℤ) * x 1 + (-65 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (-20 : ℤ) * x 7 + (-6 : ℤ) * x 14 + (-13 : ℤ) * x 21 + (32 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0480 x h
  have r5 := rank5_0483 x h
  have r6 := rank_161 x h
  have r7 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 5 * r2 + 1 * r3 + 3 * r4 + 7 * r5 + 3 * r6 + 5 * r7

theorem cut5_0201 (x : Coord) (h : Valid x) : (229173 : ℤ) ≤ (-169 : ℤ) * x 0 + (-117 : ℤ) * x 1 + (-65 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (-20 : ℤ) * x 7 + (-3 : ℤ) * x 9 + (-16 : ℤ) * x 21 + (32 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_157 x h
  have r6 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 5 * r2 + 1 * r3 + 10 * r4 + 3 * r5 + 5 * r6

theorem cut5_0202 (x : Coord) (h : Valid x) : (231278 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (16 : ℤ) * x 7 + (-1 : ℤ) * x 12 + (-16 : ℤ) * x 21 + (27 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0107 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank5_0862 x h
  have r6 := rank_173 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 1 * r5 + 4 * r6

theorem cut5_0203 (x : Coord) (h : Valid x) : (231453 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (16 : ℤ) * x 7 + (-16 : ℤ) * x 21 + (27 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0107 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 5 * r5

theorem cut5_0204 (x : Coord) (h : Valid x) : (231387 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (16 : ℤ) * x 7 + (-1 : ℤ) * x 12 + (-17 : ℤ) * x 21 + (28 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0107 x h
  have r1 := rank_097 x h
  have r2 := rank5_0348 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank5_0862 x h
  have r6 := rank_173 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 1 * r5 + 4 * r6

theorem cut5_0205 (x : Coord) (h : Valid x) : (231562 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (16 : ℤ) * x 7 + (-17 : ℤ) * x 21 + (28 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0107 x h
  have r1 := rank_097 x h
  have r2 := rank5_0348 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 5 * r5

theorem cut5_0206 (x : Coord) (h : Valid x) : (412969 : ℤ) ≤ (-305 : ℤ) * x 0 + (-213 : ℤ) * x 1 + (-134 : ℤ) * x 2 + (-43 : ℤ) * x 3 + (-13 : ℤ) * x 7 + (-33 : ℤ) * x 19 + (13 : ℤ) * x 21 + (47 : ℤ) * x 25 + (135 : ℤ) * x 26 + (227 : ℤ) * x 27 + (319 : ℤ) * x 28 := by
  have r0 := rank5_0107 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_139 x h
  have r5 := rank5_0850 x h
  have r6 := rank_171 x h
  have r7 := rank5_0917 x h
  linear_combination 1 * r0 + 11 * r1 + 12 * r2 + 2 * r3 + 3 * r4 + 1 * r5 + 13 * r6 + 3 * r7

theorem cut5_0207 (x : Coord) (h : Valid x) : (232614 : ℤ) ≤ (-169 : ℤ) * x 0 + (-117 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-30 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (5 : ℤ) * x 17 + (-16 : ℤ) * x 21 + (32 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_158 x h
  have r6 := rank_191 x h
  have r7 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 5 * r2 + 1 * r3 + 10 * r4 + 3 * r5 + 1 * r6 + 4 * r7

theorem cut5_0208 (x : Coord) (h : Valid x) : (231898 : ℤ) ≤ (-169 : ℤ) * x 0 + (-117 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-31 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (6 : ℤ) * x 10 + (-16 : ℤ) * x 21 + (32 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_158 x h
  have r6 := rank_190 x h
  linear_combination 1 * r0 + 1 * r1 + 5 * r2 + 1 * r3 + 10 * r4 + 3 * r5 + 5 * r6

theorem cut5_0209 (x : Coord) (h : Valid x) : (84331 : ℤ) ≤ (-64 : ℤ) * x 0 + (-44 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-9 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-9 : ℤ) * x 7 + (-1 : ℤ) * x 21 + (10 : ℤ) * x 25 + (27 : ℤ) * x 26 + (47 : ℤ) * x 27 + (64 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0458 x h
  have r4 := rank_146 x h
  have r5 := rank5_0949 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0210 (x : Coord) (h : Valid x) : (84718 : ℤ) ≤ (-64 : ℤ) * x 0 + (-44 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-9 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-9 : ℤ) * x 7 + (-4 : ℤ) * x 21 + (10 : ℤ) * x 25 + (27 : ℤ) * x 26 + (47 : ℤ) * x 27 + (67 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_146 x h
  have r5 := rank5_0949 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0211 (x : Coord) (h : Valid x) : (85108 : ℤ) ≤ (-64 : ℤ) * x 0 + (-44 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-9 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-6 : ℤ) * x 7 + (-4 : ℤ) * x 21 + (10 : ℤ) * x 25 + (27 : ℤ) * x 26 + (47 : ℤ) * x 27 + (67 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_146 x h
  have r5 := rank5_0949 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0212 (x : Coord) (h : Valid x) : (364086 : ℤ) ≤ (-269 : ℤ) * x 0 + (-187 : ℤ) * x 1 + (-105 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (-33 : ℤ) * x 7 + (-18 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (47 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank5_0109 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 8 * r2 + 1 * r3 + 3 * r4 + 14 * r5 + 4 * r6 + 8 * r7 + 1 * r8

theorem cut5_0213 (x : Coord) (h : Valid x) : (467456 : ℤ) ≤ (-341 : ℤ) * x 0 + (-237 : ℤ) * x 1 + (-145 : ℤ) * x 2 + (-43 : ℤ) * x 3 + (-17 : ℤ) * x 7 + (-34 : ℤ) * x 8 + (-8 : ℤ) * x 21 + (59 : ℤ) * x 25 + (153 : ℤ) * x 26 + (257 : ℤ) * x 27 + (356 : ℤ) * x 28 := by
  have r0 := rank5_0111 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank5_0194 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank5_0608 x h
  have r7 := rank5_0647 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  have r10 := rank5_0965 x h
  have r11 := rank5_0966 x h
  have r12 := rank5_1055 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 2 * r3 + 8 * r4 + 12 * r5 + 5 * r6 + 3 * r7 + 1 * r8 + 5 * r9 + 1 * r10 + 2 * r11 + 2 * r12

theorem cut5_0214 (x : Coord) (h : Valid x) : (147597 : ℤ) ≤ (-115 : ℤ) * x 0 + (-81 : ℤ) * x 1 + (-47 : ℤ) * x 2 + (-13 : ℤ) * x 3 + (9 : ℤ) * x 7 + (-12 : ℤ) * x 17 + (-5 : ℤ) * x 21 + (21 : ℤ) * x 25 + (47 : ℤ) * x 26 + (81 : ℤ) * x 27 + (115 : ℤ) * x 28 := by
  have r0 := rank5_0112 x h
  have r1 := rank_100 x h
  have r2 := rank5_0213 x h
  have r3 := rank5_0299 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank5_0537 x h
  have r7 := rank5_0690 x h
  have r8 := rank5_0697 x h
  have r9 := rank_195 x h
  have r10 := rank_196 x h
  linear_combination 1 * r0 + 3 * r1 + 1 * r2 + 1 * r3 + 4 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 2 * r10

theorem cut5_0215 (x : Coord) (h : Valid x) : (287563 : ℤ) ≤ (-215 : ℤ) * x 0 + (-149 : ℤ) * x 1 + (-94 : ℤ) * x 2 + (-29 : ℤ) * x 3 + (-5 : ℤ) * x 7 + (-16 : ℤ) * x 21 + (-12 : ℤ) * x 23 + (36 : ℤ) * x 25 + (96 : ℤ) * x 26 + (161 : ℤ) * x 27 + (227 : ℤ) * x 28 := by
  have r0 := rank5_0121 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank5_0627 x h
  have r6 := rank_157 x h
  have r7 := rank5_0837 x h
  have r8 := rank5_0905 x h
  have r9 := rank_189 x h
  linear_combination 1 * r0 + 3 * r1 + 5 * r2 + 2 * r3 + 11 * r4 + 1 * r5 + 4 * r6 + 4 * r7 + 1 * r8 + 1 * r9

theorem cut5_0216 (x : Coord) (h : Valid x) : (407958 : ℤ) ≤ (-331 : ℤ) * x 0 + (-225 : ℤ) * x 1 + (-131 : ℤ) * x 2 + (-25 : ℤ) * x 3 + (26 : ℤ) * x 7 + (-25 : ℤ) * x 21 + (-51 : ℤ) * x 23 + (50 : ℤ) * x 25 + (132 : ℤ) * x 26 + (237 : ℤ) * x 27 + (343 : ℤ) * x 28 := by
  have r0 := rank5_0121 x h
  have r1 := rank5_0137 x h
  have r2 := rank5_0138 x h
  have r3 := rank5_0252 x h
  have r4 := rank5_0540 x h
  have r5 := rank_148 x h
  have r6 := rank_157 x h
  have r7 := rank5_0837 x h
  linear_combination 1 * r0 + 12 * r1 + 7 * r2 + 2 * r3 + 19 * r4 + 4 * r5 + 5 * r6 + 3 * r7

theorem cut5_0217 (x : Coord) (h : Valid x) : (37641 : ℤ) ≤ (-32 : ℤ) * x 0 + (-22 : ℤ) * x 1 + (-12 : ℤ) * x 2 + (-5 : ℤ) * x 3 + (5 : ℤ) * x 5 + (3 : ℤ) * x 7 + (-3 : ℤ) * x 21 + (3 : ℤ) * x 25 + (12 : ℤ) * x 26 + (21 : ℤ) * x 27 + (30 : ℤ) * x 28 := by
  have r0 := rank5_0125 x h
  have r1 := rank5_0128 x h
  have r2 := rank5_0511 x h
  have r3 := rank_158 x h
  linear_combination 1 * r0 + 1 * r1 + 2 * r2 + 1 * r3

theorem cut5_0218 (x : Coord) (h : Valid x) : (49714 : ℤ) ≤ (-40 : ℤ) * x 0 + (-28 : ℤ) * x 1 + (-16 : ℤ) * x 2 + (-5 : ℤ) * x 3 + (3 : ℤ) * x 5 + (3 : ℤ) * x 21 + (5 : ℤ) * x 25 + (15 : ℤ) * x 26 + (26 : ℤ) * x 27 + (37 : ℤ) * x 28 := by
  have r0 := rank5_0125 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank5_0623 x h
  have r5 := rank5_0952 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 1 * r4 + 1 * r5

theorem cut5_0219 (x : Coord) (h : Valid x) : (450958 : ℤ) ≤ (-372 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-148 : ℤ) * x 2 + (-36 : ℤ) * x 3 + (46 : ℤ) * x 5 + (-3 : ℤ) * x 7 + (3 : ℤ) * x 21 + (36 : ℤ) * x 25 + (148 : ℤ) * x 26 + (254 : ℤ) * x 27 + (332 : ℤ) * x 28 := by
  have r0 := rank5_0125 x h
  have r1 := rank5_0128 x h
  have r2 := rank_113 x h
  have r3 := rank_140 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank5_0820 x h
  linear_combination 1 * r0 + 18 * r1 + 10 * r2 + 6 * r3 + 5 * r4 + 9 * r5 + 7 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
