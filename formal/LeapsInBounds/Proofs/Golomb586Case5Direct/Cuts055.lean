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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank038
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank068
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank113
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank121
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank130
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1100 (x : Coord) (h : Valid x) : (2211933 : ℤ) ≤ (-1644 : ℤ) * x 0 + (-1146 : ℤ) * x 1 + (-648 : ℤ) * x 2 + (-245 : ℤ) * x 3 + (-252 : ℤ) * x 7 + (178 : ℤ) * x 20 + (79 : ℤ) * x 21 + (255 : ℤ) * x 25 + (689 : ℤ) * x 26 + (1118 : ℤ) * x 27 + (1616 : ℤ) * x 28 := by
  have r0 := rank5_0081 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0197 x h
  have r5 := rank5_0280 x h
  have r6 := rank5_0305 x h
  have r7 := rank_123 x h
  have r8 := rank5_0563 x h
  have r9 := rank_180 x h
  have r10 := rank_191 x h
  have r11 := rank5_0925 x h
  have r12 := rank5_0956 x h
  have r13 := rank5_0973 x h
  have r14 := rank5_1055 x h
  linear_combination 10 * r0 + 10 * r1 + 21 * r2 + 14 * r3 + 9 * r4 + 31 * r5 + 4 * r6 + 69 * r7 + 28 * r8 + 8 * r9 + 1 * r10 + 5 * r11 + 4 * r12 + 26 * r13 + 9 * r14

theorem cut5_1101 (x : Coord) (h : Valid x) : (1053441 : ℤ) ≤ (-835 : ℤ) * x 0 + (-585 : ℤ) * x 1 + (-335 : ℤ) * x 2 + (-106 : ℤ) * x 3 + (43 : ℤ) * x 7 + (64 : ℤ) * x 21 + (-40 : ℤ) * x 24 + (109 : ℤ) * x 25 + (335 : ℤ) * x 26 + (550 : ℤ) * x 27 + (800 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0192 x h
  have r4 := rank_113 x h
  have r5 := rank_127 x h
  have r6 := rank_144 x h
  have r7 := rank_194 x h
  have r8 := rank5_0921 x h
  linear_combination 10 * r0 + 4 * r1 + 21 * r2 + 3 * r3 + 15 * r4 + 35 * r5 + 13 * r6 + 3 * r7 + 21 * r8

theorem cut5_1102 (x : Coord) (h : Valid x) : (1347874 : ℤ) ≤ (-1066 : ℤ) * x 0 + (-750 : ℤ) * x 1 + (-434 : ℤ) * x 2 + (-128 : ℤ) * x 3 + (-23 : ℤ) * x 7 + (89 : ℤ) * x 8 + (33 : ℤ) * x 21 + (118 : ℤ) * x 25 + (434 : ℤ) * x 26 + (711 : ℤ) * x 27 + (1016 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0593 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank_173 x h
  have r7 := rank_174 x h
  linear_combination 10 * r0 + 37 * r1 + 36 * r2 + 10 * r3 + 29 * r4 + 11 * r5 + 15 * r6 + 10 * r7

theorem cut5_1103 (x : Coord) (h : Valid x) : (2441688 : ℤ) ≤ (-1899 : ℤ) * x 0 + (-1345 : ℤ) * x 1 + (-791 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (57 : ℤ) * x 7 + (188 : ℤ) * x 21 + (-138 : ℤ) * x 22 + (322 : ℤ) * x 25 + (727 : ℤ) * x 26 + (1281 : ℤ) * x 27 + (1835 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0214 x h
  have r2 := rank_113 x h
  have r3 := rank5_0269 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_177 x h
  have r7 := rank_180 x h
  have r8 := rank_191 x h
  linear_combination 10 * r0 + 43 * r1 + 16 * r2 + 52 * r3 + 64 * r4 + 40 * r5 + 9 * r6 + 1 * r7 + 42 * r8

theorem cut5_1104 (x : Coord) (h : Valid x) : (2450008 : ℤ) ≤ (-1899 : ℤ) * x 0 + (-1345 : ℤ) * x 1 + (-791 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (57 : ℤ) * x 7 + (124 : ℤ) * x 21 + (-138 : ℤ) * x 22 + (322 : ℤ) * x 25 + (791 : ℤ) * x 26 + (1281 : ℤ) * x 27 + (1835 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0214 x h
  have r2 := rank_113 x h
  have r3 := rank5_0269 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank_177 x h
  have r7 := rank_180 x h
  have r8 := rank_191 x h
  linear_combination 10 * r0 + 43 * r1 + 16 * r2 + 52 * r3 + 64 * r4 + 40 * r5 + 9 * r6 + 1 * r7 + 42 * r8

theorem cut5_1105 (x : Coord) (h : Valid x) : (3071137 : ℤ) ≤ (-2382 : ℤ) * x 0 + (-1690 : ℤ) * x 1 + (-998 : ℤ) * x 2 + (-369 : ℤ) * x 3 + (206 : ℤ) * x 7 + (-101 : ℤ) * x 14 + (145 : ℤ) * x 21 + (383 : ℤ) * x 25 + (998 : ℤ) * x 26 + (1558 : ℤ) * x 27 + (2250 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0150 x h
  have r2 := rank_100 x h
  have r3 := rank_112 x h
  have r4 := rank_127 x h
  have r5 := rank5_0712 x h
  have r6 := rank_173 x h
  have r7 := rank_177 x h
  have r8 := rank_191 x h
  have r9 := rank_192 x h
  linear_combination 10 * r0 + 47 * r1 + 37 * r2 + 14 * r3 + 132 * r4 + 40 * r5 + 19 * r6 + 10 * r7 + 14 * r8 + 23 * r9

theorem cut5_1106 (x : Coord) (h : Valid x) : (1188817 : ℤ) ≤ (-897 : ℤ) * x 0 + (-617 : ℤ) * x 1 + (-386 : ℤ) * x 2 + (-110 : ℤ) * x 3 + (-42 : ℤ) * x 7 + (76 : ℤ) * x 21 + (-132 : ℤ) * x 22 + (110 : ℤ) * x 25 + (382 : ℤ) * x 26 + (666 : ℤ) * x 27 + (950 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank5_0269 x h
  have r4 := rank_120 x h
  have r5 := rank_148 x h
  have r6 := rank5_0678 x h
  have r7 := rank_177 x h
  have r8 := rank5_0980 x h
  linear_combination 10 * r0 + 53 * r1 + 15 * r2 + 10 * r3 + 4 * r4 + 24 * r5 + 8 * r6 + 10 * r7 + 8 * r8

theorem cut5_1107 (x : Coord) (h : Valid x) : (1346704 : ℤ) ≤ (-1066 : ℤ) * x 0 + (-750 : ℤ) * x 1 + (-434 : ℤ) * x 2 + (-118 : ℤ) * x 3 + (-33 : ℤ) * x 7 + (89 : ℤ) * x 8 + (33 : ℤ) * x 21 + (118 : ℤ) * x 25 + (434 : ℤ) * x 26 + (711 : ℤ) * x 27 + (1016 : ℤ) * x 28 := by
  have r0 := rank_096 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0593 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank_173 x h
  linear_combination 10 * r0 + 37 * r1 + 36 * r2 + 10 * r3 + 29 * r4 + 11 * r5 + 25 * r6

theorem cut5_1108 (x : Coord) (h : Valid x) : (2735576 : ℤ) ≤ (-2020 : ℤ) * x 0 + (-1404 : ℤ) * x 1 + (-788 : ℤ) * x 2 + (-278 : ℤ) * x 3 + (-316 : ℤ) * x 7 + (64 : ℤ) * x 21 + (68 : ℤ) * x 24 + (356 : ℤ) * x 25 + (894 : ℤ) * x 26 + (1404 : ℤ) * x 27 + (2020 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0437 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank_198 x h
  have r8 := rank5_0957 x h
  linear_combination 10 * r0 + 4 * r1 + 68 * r2 + 22 * r3 + 29 * r4 + 77 * r5 + 30 * r6 + 39 * r7 + 29 * r8

theorem cut5_1109 (x : Coord) (h : Valid x) : (4799724 : ℤ) ≤ (-3764 : ℤ) * x 0 + (-2646 : ℤ) * x 1 + (-1541 : ℤ) * x 2 + (-455 : ℤ) * x 3 + (122 : ℤ) * x 7 + (323 : ℤ) * x 21 + (-291 : ℤ) * x 23 + (501 : ℤ) * x 25 + (1567 : ℤ) * x 26 + (2533 : ℤ) * x 27 + (3651 : ℤ) * x 28 := by
  have r0 := rank5_0123 x h
  have r1 := rank5_0124 x h
  have r2 := rank5_0138 x h
  have r3 := rank_100 x h
  have r4 := rank5_0252 x h
  have r5 := rank5_0285 x h
  have r6 := rank5_0331 x h
  have r7 := rank_127 x h
  have r8 := rank5_0546 x h
  have r9 := rank5_0651 x h
  have r10 := rank_148 x h
  have r11 := rank_161 x h
  have r12 := rank5_0840 x h
  have r13 := rank5_0844 x h
  have r14 := rank5_0907 x h
  have r15 := rank5_0979 x h
  have r16 := rank5_1048 x h
  linear_combination 10 * r0 + 16 * r1 + 106 * r2 + 35 * r3 + 1 * r4 + 42 * r5 + 31 * r6 + 126 * r7 + 1 * r8 + 13 * r9 + 71 * r10 + 1 * r11 + 39 * r12 + 16 * r13 + 18 * r14 + 32 * r15 + 1 * r16

theorem cut5_1110 (x : Coord) (h : Valid x) : (1430277 : ℤ) ≤ (-1085 : ℤ) * x 0 + (-790 : ℤ) * x 1 + (-464 : ℤ) * x 2 + (-138 : ℤ) * x 3 + (40 : ℤ) * x 5 + (-67 : ℤ) * x 7 + (129 : ℤ) * x 21 + (138 : ℤ) * x 25 + (433 : ℤ) * x 26 + (749 : ℤ) * x 27 + (1055 : ℤ) * x 28 := by
  have r0 := rank5_0125 x h
  have r1 := rank5_0128 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_120 x h
  have r6 := rank5_0623 x h
  have r7 := rank_148 x h
  have r8 := rank_180 x h
  have r9 := rank5_1055 x h
  linear_combination 10 * r0 + 5 * r1 + 32 * r2 + 20 * r3 + 8 * r4 + 31 * r5 + 15 * r6 + 10 * r7 + 24 * r8 + 8 * r9

theorem cut5_1111 (x : Coord) (h : Valid x) : (458089 : ℤ) ≤ (-368 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-152 : ℤ) * x 2 + (-49 : ℤ) * x 3 + (29 : ℤ) * x 5 + (14 : ℤ) * x 7 + (12 : ℤ) * x 21 + (49 : ℤ) * x 25 + (152 : ℤ) * x 26 + (242 : ℤ) * x 27 + (331 : ℤ) * x 28 := by
  have r0 := rank5_0128 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0601 x h
  have r5 := rank_158 x h
  have r6 := rank5_0820 x h
  linear_combination 10 * r0 + 6 * r1 + 6 * r2 + 13 * r3 + 5 * r4 + 5 * r5 + 9 * r6

theorem cut5_1112 (x : Coord) (h : Valid x) : (405744 : ℤ) ≤ (-315 : ℤ) * x 0 + (-225 : ℤ) * x 1 + (-135 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (16 : ℤ) * x 20 + (11 : ℤ) * x 21 + (45 : ℤ) * x 25 + (130 : ℤ) * x 26 + (205 : ℤ) * x 27 + (295 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0186 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0560 x h
  have r5 := rank5_0563 x h
  have r6 := rank_173 x h
  have r7 := rank_174 x h
  have r8 := rank5_1050 x h
  linear_combination 10 * r0 + 1 * r1 + 4 * r2 + 15 * r3 + 1 * r4 + 4 * r5 + 8 * r6 + 1 * r7 + 1 * r8

theorem cut5_1113 (x : Coord) (h : Valid x) : (455642 : ℤ) ≤ (-350 : ℤ) * x 0 + (-250 : ℤ) * x 1 + (-152 : ℤ) * x 2 + (-61 : ℤ) * x 3 + (30 : ℤ) * x 7 + (8 : ℤ) * x 21 + (29 : ℤ) * x 24 + (52 : ℤ) * x 25 + (150 : ℤ) * x 26 + (223 : ℤ) * x 27 + (321 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_099 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0453 x h
  have r4 := rank_147 x h
  have r5 := rank_165 x h
  have r6 := rank5_0797 x h
  have r7 := rank5_0888 x h
  have r8 := rank5_0950 x h
  linear_combination 10 * r0 + 2 * r1 + 2 * r2 + 20 * r3 + 6 * r4 + 5 * r5 + 2 * r6 + 1 * r7 + 2 * r8

theorem cut5_1114 (x : Coord) (h : Valid x) : (444552 : ℤ) ≤ (-332 : ℤ) * x 0 + (-232 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (-20 : ℤ) * x 7 + (-37 : ℤ) * x 16 + (46 : ℤ) * x 21 + (51 : ℤ) * x 25 + (147 : ℤ) * x 26 + (230 : ℤ) * x 27 + (329 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0196 x h
  have r2 := rank5_0285 x h
  have r3 := rank5_0397 x h
  have r4 := rank_121 x h
  have r5 := rank5_0614 x h
  have r6 := rank5_0791 x h
  have r7 := rank_180 x h
  have r8 := rank_191 x h
  linear_combination 10 * r0 + 2 * r1 + 15 * r2 + 2 * r3 + 1 * r4 + 1 * r5 + 17 * r6 + 1 * r7 + 1 * r8

theorem cut5_1115 (x : Coord) (h : Valid x) : (912126 : ℤ) ≤ (-693 : ℤ) * x 0 + (-493 : ℤ) * x 1 + (-300 : ℤ) * x 2 + (-100 : ℤ) * x 3 + (39 : ℤ) * x 7 + (-37 : ℤ) * x 10 + (34 : ℤ) * x 21 + (122 : ℤ) * x 25 + (300 : ℤ) * x 26 + (464 : ℤ) * x 27 + (664 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0585 x h
  have r5 := rank_142 x h
  have r6 := rank_187 x h
  have r7 := rank_191 x h
  linear_combination 10 * r0 + 15 * r1 + 9 * r2 + 29 * r3 + 7 * r4 + 8 * r5 + 15 * r6 + 7 * r7

theorem cut5_1116 (x : Coord) (h : Valid x) : (912126 : ℤ) ≤ (-664 : ℤ) * x 0 + (-464 : ℤ) * x 1 + (-300 : ℤ) * x 2 + (-100 : ℤ) * x 3 + (-19 : ℤ) * x 7 + (-37 : ℤ) * x 10 + (-24 : ℤ) * x 21 + (122 : ℤ) * x 25 + (300 : ℤ) * x 26 + (493 : ℤ) * x 27 + (693 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank5_0585 x h
  have r5 := rank_142 x h
  have r6 := rank_187 x h
  have r7 := rank_191 x h
  linear_combination 10 * r0 + 15 * r1 + 9 * r2 + 29 * r3 + 7 * r4 + 8 * r5 + 15 * r6 + 7 * r7

theorem cut5_1117 (x : Coord) (h : Valid x) : (919753 : ℤ) ≤ (-693 : ℤ) * x 0 + (-493 : ℤ) * x 1 + (-300 : ℤ) * x 2 + (-100 : ℤ) * x 3 + (39 : ℤ) * x 7 + (-37 : ℤ) * x 10 + (-24 : ℤ) * x 21 + (122 : ℤ) * x 25 + (300 : ℤ) * x 26 + (493 : ℤ) * x 27 + (693 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0585 x h
  have r5 := rank_142 x h
  have r6 := rank_187 x h
  have r7 := rank_191 x h
  linear_combination 10 * r0 + 15 * r1 + 9 * r2 + 29 * r3 + 7 * r4 + 8 * r5 + 15 * r6 + 7 * r7

theorem cut5_1118 (x : Coord) (h : Valid x) : (2778031 : ℤ) ≤ (-2053 : ℤ) * x 0 + (-1433 : ℤ) * x 1 + (-924 : ℤ) * x 2 + (-310 : ℤ) * x 3 + (-226 : ℤ) * x 7 + (166 : ℤ) * x 21 + (372 : ℤ) * x 22 + (310 : ℤ) * x 25 + (824 : ℤ) * x 26 + (1330 : ℤ) * x 27 + (1944 : ℤ) * x 28 := by
  have r0 := rank5_0182 x h
  have r1 := rank_104 x h
  have r2 := rank5_0194 x h
  have r3 := rank5_0232 x h
  have r4 := rank5_0233 x h
  have r5 := rank5_0561 x h
  have r6 := rank5_0592 x h
  have r7 := rank5_0593 x h
  have r8 := rank5_0796 x h
  have r9 := rank5_0803 x h
  have r10 := rank_180 x h
  have r11 := rank5_1042 x h
  linear_combination 10 * r0 + 60 * r1 + 6 * r2 + 98 * r3 + 2 * r4 + 6 * r5 + 13 * r6 + 3 * r7 + 40 * r8 + 58 * r9 + 8 * r10 + 6 * r11

theorem cut5_1119 (x : Coord) (h : Valid x) : (1285765 : ℤ) ≤ (-1136 : ℤ) * x 0 + (-752 : ℤ) * x 1 + (-368 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (82 : ℤ) * x 7 + (4 : ℤ) * x 21 + (-208 : ℤ) * x 24 + (54 : ℤ) * x 25 + (394 : ℤ) * x 26 + (778 : ℤ) * x 27 + (1162 : ℤ) * x 28 := by
  have r0 := rank5_0013 x h
  have r1 := rank5_0016 x h
  have r2 := rank5_0044 x h
  have r3 := rank5_0051 x h
  have r4 := rank_097 x h
  have r5 := rank5_0172 x h
  have r6 := rank_113 x h
  have r7 := rank_138 x h
  have r8 := rank_144 x h
  have r9 := rank_154 x h
  have r10 := rank_194 x h
  linear_combination 11 * r0 + 15 * r1 + 11 * r2 + 15 * r3 + 20 * r4 + 15 * r5 + 16 * r6 + 44 * r7 + 1 * r8 + 29 * r9 + 15 * r10


end LeapsInBounds.Proofs.Golomb586Case5Direct
