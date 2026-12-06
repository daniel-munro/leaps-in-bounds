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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank038
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank121
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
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

theorem cut5_0480 (x : Coord) (h : Valid x) : (1550135 : ℤ) ≤ (-1150 : ℤ) * x 0 + (-804 : ℤ) * x 1 + (-458 : ℤ) * x 2 + (-164 : ℤ) * x 3 + (-168 : ℤ) * x 7 + (74 : ℤ) * x 20 + (64 : ℤ) * x 21 + (181 : ℤ) * x 25 + (507 : ℤ) * x 26 + (786 : ℤ) * x 27 + (1132 : ℤ) * x 28 := by
  have r0 := rank5_0081 x h
  have r1 := rank5_0138 x h
  have r2 := rank_098 x h
  have r3 := rank5_0181 x h
  have r4 := rank_113 x h
  have r5 := rank_115 x h
  have r6 := rank5_0304 x h
  have r7 := rank_123 x h
  have r8 := rank5_0593 x h
  have r9 := rank_177 x h
  have r10 := rank_180 x h
  have r11 := rank_191 x h
  have r12 := rank_198 x h
  have r13 := rank5_0956 x h
  have r14 := rank5_0973 x h
  have r15 := rank5_1055 x h
  linear_combination 4 * r0 + 4 * r1 + 26 * r2 + 9 * r3 + 13 * r4 + 3 * r5 + 9 * r6 + 49 * r7 + 18 * r8 + 4 * r9 + 5 * r10 + 8 * r11 + 3 * r12 + 6 * r13 + 3 * r14 + 9 * r15

theorem cut5_0481 (x : Coord) (h : Valid x) : (1134335 : ℤ) ≤ (-887 : ℤ) * x 0 + (-629 : ℤ) * x 1 + (-371 : ℤ) * x 2 + (-117 : ℤ) * x 3 + (41 : ℤ) * x 7 + (96 : ℤ) * x 21 + (-25 : ℤ) * x 22 + (113 : ℤ) * x 25 + (335 : ℤ) * x 26 + (593 : ℤ) * x 27 + (851 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank5_0173 x h
  have r3 := rank_113 x h
  have r4 := rank5_0269 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_173 x h
  have r8 := rank_175 x h
  have r9 := rank_181 x h
  linear_combination 4 * r0 + 4 * r1 + 21 * r2 + 18 * r3 + 4 * r4 + 36 * r5 + 16 * r6 + 1 * r7 + 21 * r8 + 4 * r9

theorem cut5_0482 (x : Coord) (h : Valid x) : (768225 : ℤ) ≤ (-581 : ℤ) * x 0 + (-424 : ℤ) * x 1 + (-248 : ℤ) * x 2 + (-75 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (65 : ℤ) * x 21 + (-45 : ℤ) * x 22 + (97 : ℤ) * x 25 + (229 : ℤ) * x 26 + (405 : ℤ) * x 27 + (581 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0214 x h
  have r2 := rank_113 x h
  have r3 := rank5_0269 x h
  have r4 := rank_120 x h
  have r5 := rank_148 x h
  have r6 := rank5_0678 x h
  have r7 := rank_180 x h
  have r8 := rank_191 x h
  have r9 := rank5_0980 x h
  linear_combination 4 * r0 + 13 * r1 + 10 * r2 + 13 * r3 + 19 * r4 + 10 * r5 + 3 * r6 + 4 * r7 + 9 * r8 + 3 * r9

theorem cut5_0483 (x : Coord) (h : Valid x) : (1144250 : ℤ) ≤ (-887 : ℤ) * x 0 + (-629 : ℤ) * x 1 + (-371 : ℤ) * x 2 + (-113 : ℤ) * x 3 + (41 : ℤ) * x 7 + (-55 : ℤ) * x 18 + (60 : ℤ) * x 21 + (139 : ℤ) * x 25 + (371 : ℤ) * x 26 + (593 : ℤ) * x 27 + (851 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0191 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_185 x h
  have r6 := rank_187 x h
  linear_combination 4 * r0 + 25 * r1 + 22 * r2 + 36 * r3 + 16 * r4 + 1 * r5 + 25 * r6

theorem cut5_0484 (x : Coord) (h : Valid x) : (1576283 : ℤ) ≤ (-1223 : ℤ) * x 0 + (-869 : ℤ) * x 1 + (-515 : ℤ) * x 2 + (-199 : ℤ) * x 3 + (28 : ℤ) * x 7 + (58 : ℤ) * x 11 + (133 : ℤ) * x 21 + (161 : ℤ) * x 25 + (459 : ℤ) * x 26 + (813 : ℤ) * x 27 + (1154 : ℤ) * x 28 := by
  have r0 := rank5_0089 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0269 x h
  have r5 := rank_121 x h
  have r6 := rank5_0613 x h
  have r7 := rank_148 x h
  have r8 := rank_176 x h
  linear_combination 4 * r0 + 7 * r1 + 34 * r2 + 9 * r3 + 9 * r4 + 56 * r5 + 4 * r6 + 16 * r7 + 38 * r8

theorem cut5_0485 (x : Coord) (h : Valid x) : (623237 : ℤ) ≤ (-456 : ℤ) * x 0 + (-312 : ℤ) * x 1 + (-193 : ℤ) * x 2 + (-49 : ℤ) * x 3 + (-58 : ℤ) * x 5 + (-9 : ℤ) * x 7 + (-33 : ℤ) * x 21 + (84 : ℤ) * x 25 + (208 : ℤ) * x 26 + (337 : ℤ) * x 27 + (481 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0121 x h
  have r2 := rank5_0122 x h
  have r3 := rank_114 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank5_0951 x h
  linear_combination 4 * r0 + 4 * r1 + 11 * r2 + 5 * r3 + 25 * r4 + 7 * r5 + 16 * r6

theorem cut5_0486 (x : Coord) (h : Valid x) : (623037 : ℤ) ≤ (-456 : ℤ) * x 0 + (-312 : ℤ) * x 1 + (-193 : ℤ) * x 2 + (-49 : ℤ) * x 3 + (-54 : ℤ) * x 5 + (-13 : ℤ) * x 7 + (-33 : ℤ) * x 21 + (84 : ℤ) * x 25 + (208 : ℤ) * x 26 + (337 : ℤ) * x 27 + (481 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0122 x h
  have r2 := rank_113 x h
  have r3 := rank_114 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank5_0951 x h
  linear_combination 4 * r0 + 15 * r1 + 4 * r2 + 1 * r3 + 25 * r4 + 7 * r5 + 16 * r6

theorem cut5_0487 (x : Coord) (h : Valid x) : (972833 : ℤ) ≤ (-768 : ℤ) * x 0 + (-544 : ℤ) * x 1 + (-320 : ℤ) * x 2 + (-99 : ℤ) * x 3 + (65 : ℤ) * x 7 + (28 : ℤ) * x 21 + (-26 : ℤ) * x 23 + (116 : ℤ) * x 25 + (320 : ℤ) * x 26 + (502 : ℤ) * x 27 + (726 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank5_0837 x h
  have r6 := rank5_0840 x h
  have r7 := rank5_0952 x h
  linear_combination 4 * r0 + 27 * r1 + 5 * r2 + 42 * r3 + 13 * r4 + 13 * r5 + 5 * r6 + 3 * r7

theorem cut5_0488 (x : Coord) (h : Valid x) : (265797 : ℤ) ≤ (-195 : ℤ) * x 0 + (-135 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-28 : ℤ) * x 3 + (-14 : ℤ) * x 5 + (-21 : ℤ) * x 7 + (14 : ℤ) * x 21 + (36 : ℤ) * x 25 + (88 : ℤ) * x 26 + (135 : ℤ) * x 27 + (195 : ℤ) * x 28 := by
  have r0 := rank5_0096 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank_123 x h
  have r4 := rank_148 x h
  have r5 := rank5_0771 x h
  have r6 := rank_191 x h
  have r7 := rank5_0951 x h
  linear_combination 4 * r0 + 3 * r1 + 5 * r2 + 7 * r3 + 1 * r4 + 6 * r5 + 3 * r6 + 1 * r7

theorem cut5_0489 (x : Coord) (h : Valid x) : (2293563 : ℤ) ≤ (-1733 : ℤ) * x 0 + (-1213 : ℤ) * x 1 + (-757 : ℤ) * x 2 + (-246 : ℤ) * x 3 + (-63 : ℤ) * x 7 + (245 : ℤ) * x 21 + (-91 : ℤ) * x 23 + (248 : ℤ) * x 25 + (726 : ℤ) * x 26 + (1182 : ℤ) * x 27 + (1702 : ℤ) * x 28 := by
  have r0 := rank5_0098 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0335 x h
  have r6 := rank5_0336 x h
  have r7 := rank5_0340 x h
  have r8 := rank_121 x h
  have r9 := rank_148 x h
  have r10 := rank5_0777 x h
  have r11 := rank_175 x h
  have r12 := rank_180 x h
  have r13 := rank5_0876 x h
  have r14 := rank5_0979 x h
  have r15 := rank5_1048 x h
  linear_combination 4 * r0 + 10 * r1 + 44 * r2 + 10 * r3 + 59 * r4 + 3 * r5 + 2 * r6 + 2 * r7 + 31 * r8 + 9 * r9 + 64 * r10 + 3 * r11 + 5 * r12 + 5 * r13 + 7 * r14 + 2 * r15

theorem cut5_0490 (x : Coord) (h : Valid x) : (11730991 : ℤ) ≤ (-8975 : ℤ) * x 0 + (-6119 : ℤ) * x 1 + (-3732 : ℤ) * x 2 + (-876 : ℤ) * x 3 + (-646 : ℤ) * x 7 + (586 : ℤ) * x 21 + (-1211 : ℤ) * x 23 + (1209 : ℤ) * x 25 + (3732 : ℤ) * x 26 + (6588 : ℤ) * x 27 + (9444 : ℤ) * x 28 := by
  have r0 := rank5_0135 x h
  have r1 := rank5_0137 x h
  have r2 := rank5_0138 x h
  have r3 := rank5_0252 x h
  have r4 := rank_113 x h
  have r5 := rank5_0365 x h
  have r6 := rank5_0369 x h
  have r7 := rank5_0370 x h
  have r8 := rank5_0651 x h
  have r9 := rank5_0666 x h
  have r10 := rank_157 x h
  have r11 := rank5_0719 x h
  have r12 := rank5_0843 x h
  have r13 := rank5_0951 x h
  have r14 := rank5_1048 x h
  linear_combination 4 * r0 + 242 * r1 + 234 * r2 + 119 * r3 + 213 * r4 + 4 * r5 + 26 * r6 + 30 * r7 + 4 * r8 + 219 * r9 + 93 * r10 + 26 * r11 + 30 * r12 + 154 * r13 + 30 * r14

theorem cut5_0491 (x : Coord) (h : Valid x) : (340245 : ℤ) ≤ (-245 : ℤ) * x 0 + (-171 : ℤ) * x 1 + (-110 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (-27 : ℤ) * x 7 + (-30 : ℤ) * x 19 + (28 : ℤ) * x 21 + (37 : ℤ) * x 25 + (111 : ℤ) * x 26 + (185 : ℤ) * x 27 + (259 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank5_0198 x h
  have r4 := rank_113 x h
  have r5 := rank5_0863 x h
  have r6 := rank_171 x h
  have r7 := rank5_0875 x h
  have r8 := rank5_1051 x h
  linear_combination 4 * r0 + 1 * r1 + 3 * r2 + 1 * r3 + 13 * r4 + 1 * r5 + 9 * r6 + 4 * r7 + 1 * r8

theorem cut5_0492 (x : Coord) (h : Valid x) : (230082 : ℤ) ≤ (-165 : ℤ) * x 0 + (-115 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-25 : ℤ) * x 3 + (-12 : ℤ) * x 4 + (-3 : ℤ) * x 7 + (-15 : ℤ) * x 21 + (34 : ℤ) * x 25 + (76 : ℤ) * x 26 + (125 : ℤ) * x 27 + (175 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0182 x h
  have r2 := rank5_0222 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_137 x h
  have r6 := rank_154 x h
  have r7 := rank5_0917 x h
  have r8 := rank5_1004 x h
  linear_combination 4 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 7 * r4 + 3 * r5 + 3 * r6 + 4 * r7 + 1 * r8

theorem cut5_0493 (x : Coord) (h : Valid x) : (228684 : ℤ) ≤ (-165 : ℤ) * x 0 + (-115 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-25 : ℤ) * x 3 + (-6 : ℤ) * x 6 + (-8 : ℤ) * x 7 + (-15 : ℤ) * x 21 + (34 : ℤ) * x 25 + (75 : ℤ) * x 26 + (125 : ℤ) * x 27 + (175 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_109 x h
  have r2 := rank_133 x h
  have r3 := rank_141 x h
  have r4 := rank_142 x h
  have r5 := rank_185 x h
  have r6 := rank_189 x h
  have r7 := rank_191 x h
  linear_combination 4 * r0 + 3 * r1 + 10 * r2 + 1 * r3 + 1 * r4 + 2 * r5 + 3 * r6 + 1 * r7

theorem cut5_0494 (x : Coord) (h : Valid x) : (145173 : ℤ) ≤ (-107 : ℤ) * x 0 + (-75 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (-10 : ℤ) * x 19 + (8 : ℤ) * x 21 + (16 : ℤ) * x 25 + (48 : ℤ) * x 26 + (78 : ℤ) * x 27 + (110 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_171 x h
  have r4 := rank_173 x h
  linear_combination 4 * r0 + 4 * r1 + 2 * r2 + 5 * r3 + 1 * r4

theorem cut5_0495 (x : Coord) (h : Valid x) : (361420 : ℤ) ≤ (-280 : ℤ) * x 0 + (-200 : ℤ) * x 1 + (-120 : ℤ) * x 2 + (-48 : ℤ) * x 3 + (12 : ℤ) * x 7 + (19 : ℤ) * x 13 + (22 : ℤ) * x 21 + (40 : ℤ) * x 25 + (107 : ℤ) * x 26 + (184 : ℤ) * x 27 + (264 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank5_0271 x h
  have r4 := rank5_0388 x h
  have r5 := rank5_0574 x h
  have r6 := rank_142 x h
  have r7 := rank5_0782 x h
  have r8 := rank_178 x h
  have r9 := rank_181 x h
  linear_combination 4 * r0 + 5 * r1 + 1 * r2 + 3 * r3 + 13 * r4 + 2 * r5 + 3 * r6 + 1 * r7 + 5 * r8 + 3 * r9

theorem cut5_0496 (x : Coord) (h : Valid x) : (2062972 : ℤ) ≤ (-1533 : ℤ) * x 0 + (-1125 : ℤ) * x 1 + (-675 : ℤ) * x 2 + (-225 : ℤ) * x 3 + (-84 : ℤ) * x 7 + (111 : ℤ) * x 20 + (168 : ℤ) * x 21 + (225 : ℤ) * x 25 + (596 : ℤ) * x 26 + (1046 : ℤ) * x 27 + (1496 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0198 x h
  have r3 := rank_113 x h
  have r4 := rank_120 x h
  have r5 := rank5_0563 x h
  have r6 := rank_180 x h
  have r7 := rank5_1055 x h
  linear_combination 4 * r0 + 31 * r1 + 17 * r2 + 46 * r3 + 42 * r4 + 37 * r5 + 31 * r6 + 17 * r7

theorem cut5_0497 (x : Coord) (h : Valid x) : (1737956 : ℤ) ≤ (-1316 : ℤ) * x 0 + (-940 : ℤ) * x 1 + (-564 : ℤ) * x 2 + (-211 : ℤ) * x 3 + (-58 : ℤ) * x 4 + (68 : ℤ) * x 7 + (158 : ℤ) * x 21 + (226 : ℤ) * x 25 + (503 : ℤ) * x 26 + (879 : ℤ) * x 27 + (1255 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank5_0289 x h
  have r4 := rank_121 x h
  have r5 := rank_144 x h
  have r6 := rank5_0913 x h
  have r7 := rank_194 x h
  have r8 := rank5_0921 x h
  have r9 := rank5_1055 x h
  linear_combination 4 * r0 + 43 * r1 + 12 * r2 + 5 * r3 + 61 * r4 + 20 * r5 + 5 * r6 + 10 * r7 + 23 * r8 + 5 * r9

theorem cut5_0498 (x : Coord) (h : Valid x) : (143010 : ℤ) ≤ (-105 : ℤ) * x 0 + (-73 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (-8 : ℤ) * x 7 + (-4 : ℤ) * x 17 + (14 : ℤ) * x 21 + (16 : ℤ) * x 25 + (46 : ℤ) * x 26 + (73 : ℤ) * x 27 + (105 : ℤ) * x 28 := by
  have r0 := rank_100 x h
  have r1 := rank_113 x h
  have r2 := rank_119 x h
  have r3 := rank5_0796 x h
  have r4 := rank_173 x h
  linear_combination 4 * r0 + 4 * r1 + 2 * r2 + 5 * r3 + 1 * r4

theorem cut5_0499 (x : Coord) (h : Valid x) : (143266 : ℤ) ≤ (-105 : ℤ) * x 0 + (-75 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (-4 : ℤ) * x 17 + (14 : ℤ) * x 21 + (16 : ℤ) * x 25 + (46 : ℤ) * x 26 + (73 : ℤ) * x 27 + (105 : ℤ) * x 28 := by
  have r0 := rank_100 x h
  have r1 := rank_113 x h
  have r2 := rank_120 x h
  have r3 := rank5_0796 x h
  have r4 := rank_173 x h
  linear_combination 4 * r0 + 4 * r1 + 2 * r2 + 5 * r3 + 1 * r4


end LeapsInBounds.Proofs.Golomb586Case5Direct
