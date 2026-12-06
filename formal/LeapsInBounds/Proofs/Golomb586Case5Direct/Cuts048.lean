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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank038
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank130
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

theorem cut5_0960 (x : Coord) (h : Valid x) : (1026957 : ℤ) ≤ (-765 : ℤ) * x 0 + (-529 : ℤ) * x 1 + (-330 : ℤ) * x 2 + (-94 : ℤ) * x 3 + (-26 : ℤ) * x 7 + (-84 : ℤ) * x 17 + (-8 : ℤ) * x 21 + (130 : ℤ) * x 25 + (338 : ℤ) * x 26 + (566 : ℤ) * x 27 + (802 : ℤ) * x 28 := by
  have r0 := rank5_0091 x h
  have r1 := rank_100 x h
  have r2 := rank5_0213 x h
  have r3 := rank5_0299 x h
  have r4 := rank_133 x h
  have r5 := rank5_0638 x h
  have r6 := rank5_0639 x h
  have r7 := rank_196 x h
  have r8 := rank5_0947 x h
  have r9 := rank5_1009 x h
  linear_combination 6 * r0 + 16 * r1 + 12 * r2 + 12 * r3 + 34 * r4 + 3 * r5 + 11 * r6 + 14 * r7 + 2 * r8 + 8 * r9

theorem cut5_0961 (x : Coord) (h : Valid x) : (1200209 : ℤ) ≤ (-900 : ℤ) * x 0 + (-624 : ℤ) * x 1 + (-351 : ℤ) * x 2 + (-114 : ℤ) * x 3 + (-87 : ℤ) * x 7 + (-80 : ℤ) * x 17 + (74 : ℤ) * x 21 + (159 : ℤ) * x 25 + (393 : ℤ) * x 26 + (627 : ℤ) * x 27 + (903 : ℤ) * x 28 := by
  have r0 := rank5_0091 x h
  have r1 := rank_100 x h
  have r2 := rank_110 x h
  have r3 := rank5_0299 x h
  have r4 := rank5_0310 x h
  have r5 := rank5_0429 x h
  have r6 := rank_123 x h
  have r7 := rank5_0637 x h
  have r8 := rank_144 x h
  have r9 := rank_157 x h
  have r10 := rank_189 x h
  have r11 := rank_196 x h
  have r12 := rank5_0947 x h
  have r13 := rank5_1010 x h
  have r14 := rank5_1061 x h
  linear_combination 6 * r0 + 18 * r1 + 15 * r2 + 13 * r3 + 2 * r4 + 2 * r5 + 37 * r6 + 3 * r7 + 12 * r8 + 2 * r9 + 4 * r10 + 12 * r11 + 7 * r12 + 3 * r13 + 2 * r14

theorem cut5_0962 (x : Coord) (h : Valid x) : (1485810 : ℤ) ≤ (-1107 : ℤ) * x 0 + (-763 : ℤ) * x 1 + (-483 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-23 : ℤ) * x 7 + (-52 : ℤ) * x 12 + (-99 : ℤ) * x 21 + (185 : ℤ) * x 25 + (483 : ℤ) * x 26 + (827 : ℤ) * x 27 + (1171 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank5_0105 x h
  have r2 := rank5_0155 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_157 x h
  have r7 := rank5_0862 x h
  have r8 := rank5_0951 x h
  linear_combination 6 * r0 + 7 * r1 + 20 * r2 + 15 * r3 + 8 * r4 + 64 * r5 + 20 * r6 + 19 * r7 + 13 * r8

theorem cut5_0963 (x : Coord) (h : Valid x) : (316227 : ℤ) ≤ (-244 : ℤ) * x 0 + (-172 : ℤ) * x 1 + (-100 : ℤ) * x 2 + (-32 : ℤ) * x 3 + (-21 : ℤ) * x 5 + (23 : ℤ) * x 7 + (14 : ℤ) * x 21 + (39 : ℤ) * x 25 + (101 : ℤ) * x 26 + (160 : ℤ) * x 27 + (232 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0123 x h
  have r2 := rank5_0138 x h
  have r3 := rank5_0141 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0335 x h
  have r6 := rank_127 x h
  have r7 := rank_148 x h
  have r8 := rank5_0840 x h
  have r9 := rank_180 x h
  have r10 := rank5_0921 x h
  have r11 := rank5_0952 x h
  have r12 := rank5_0979 x h
  linear_combination 6 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 2 * r4 + 1 * r5 + 12 * r6 + 4 * r7 + 3 * r8 + 1 * r9 + 1 * r10 + 2 * r11 + 1 * r12

theorem cut5_0964 (x : Coord) (h : Valid x) : (625131 : ℤ) ≤ (-483 : ℤ) * x 0 + (-341 : ℤ) * x 1 + (-199 : ℤ) * x 2 + (-63 : ℤ) * x 3 + (-54 : ℤ) * x 5 + (67 : ℤ) * x 7 + (11 : ℤ) * x 21 + (88 : ℤ) * x 25 + (210 : ℤ) * x 26 + (311 : ℤ) * x 27 + (453 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0121 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank5_0837 x h
  have r6 := rank5_0840 x h
  have r7 := rank5_0952 x h
  linear_combination 6 * r0 + 11 * r1 + 1 * r2 + 30 * r3 + 8 * r4 + 8 * r5 + 1 * r6 + 6 * r7

theorem cut5_0965 (x : Coord) (h : Valid x) : (726951 : ℤ) ≤ (-559 : ℤ) * x 0 + (-393 : ℤ) * x 1 + (-227 : ℤ) * x 2 + (-75 : ℤ) * x 3 + (-62 : ℤ) * x 5 + (63 : ℤ) * x 7 + (23 : ℤ) * x 21 + (96 : ℤ) * x 25 + (242 : ℤ) * x 26 + (363 : ℤ) * x 27 + (529 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0121 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank5_0840 x h
  have r6 := rank5_0952 x h
  linear_combination 6 * r0 + 15 * r1 + 5 * r2 + 30 * r3 + 8 * r4 + 5 * r5 + 14 * r6

theorem cut5_0966 (x : Coord) (h : Valid x) : (726596 : ℤ) ≤ (-559 : ℤ) * x 0 + (-393 : ℤ) * x 1 + (-227 : ℤ) * x 2 + (-70 : ℤ) * x 3 + (-67 : ℤ) * x 5 + (63 : ℤ) * x 7 + (23 : ℤ) * x 21 + (96 : ℤ) * x 25 + (242 : ℤ) * x 26 + (363 : ℤ) * x 27 + (529 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0121 x h
  have r2 := rank5_0287 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank5_0840 x h
  have r6 := rank5_0951 x h
  have r7 := rank5_0952 x h
  linear_combination 6 * r0 + 15 * r1 + 5 * r2 + 30 * r3 + 8 * r4 + 5 * r5 + 5 * r6 + 9 * r7

theorem cut5_0967 (x : Coord) (h : Valid x) : (734486 : ℤ) ≤ (-559 : ℤ) * x 0 + (-393 : ℤ) * x 1 + (-227 : ℤ) * x 2 + (-70 : ℤ) * x 3 + (-67 : ℤ) * x 5 + (63 : ℤ) * x 7 + (-37 : ℤ) * x 21 + (96 : ℤ) * x 25 + (242 : ℤ) * x 26 + (393 : ℤ) * x 27 + (559 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0121 x h
  have r2 := rank5_0287 x h
  have r3 := rank_136 x h
  have r4 := rank_148 x h
  have r5 := rank5_0840 x h
  have r6 := rank5_0951 x h
  have r7 := rank5_0952 x h
  linear_combination 6 * r0 + 15 * r1 + 5 * r2 + 30 * r3 + 8 * r4 + 5 * r5 + 5 * r6 + 9 * r7

theorem cut5_0968 (x : Coord) (h : Valid x) : (1581501 : ℤ) ≤ (-1244 : ℤ) * x 0 + (-878 : ℤ) * x 1 + (-512 : ℤ) * x 2 + (-159 : ℤ) * x 3 + (51 : ℤ) * x 7 + (161 : ℤ) * x 21 + (-74 : ℤ) * x 23 + (165 : ℤ) * x 25 + (464 : ℤ) * x 26 + (830 : ℤ) * x 27 + (1196 : ℤ) * x 28 := by
  have r0 := rank5_0098 x h
  have r1 := rank5_0138 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0331 x h
  have r5 := rank5_0335 x h
  have r6 := rank_121 x h
  have r7 := rank_148 x h
  have r8 := rank5_0840 x h
  have r9 := rank5_0842 x h
  have r10 := rank5_0844 x h
  have r11 := rank5_0939 x h
  linear_combination 6 * r0 + 26 * r1 + 20 * r2 + 10 * r3 + 7 * r4 + 6 * r5 + 48 * r6 + 24 * r7 + 10 * r8 + 7 * r9 + 6 * r10 + 13 * r11

theorem cut5_0969 (x : Coord) (h : Valid x) : (1914873 : ℤ) ≤ (-1495 : ℤ) * x 0 + (-1045 : ℤ) * x 1 + (-616 : ℤ) * x 2 + (-182 : ℤ) * x 3 + (112 : ℤ) * x 5 + (-118 : ℤ) * x 7 + (139 : ℤ) * x 21 + (174 : ℤ) * x 25 + (595 : ℤ) * x 26 + (1037 : ℤ) * x 27 + (1399 : ℤ) * x 28 := by
  have r0 := rank5_0125 x h
  have r1 := rank5_0128 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0346 x h
  have r5 := rank_119 x h
  have r6 := rank5_0601 x h
  have r7 := rank5_0623 x h
  have r8 := rank_180 x h
  have r9 := rank5_0960 x h
  have r10 := rank5_1041 x h
  linear_combination 6 * r0 + 39 * r1 + 24 * r2 + 44 * r3 + 8 * r4 + 21 * r5 + 2 * r6 + 41 * r7 + 24 * r8 + 8 * r9 + 8 * r10

theorem cut5_0970 (x : Coord) (h : Valid x) : (184035 : ℤ) ≤ (-145 : ℤ) * x 0 + (-101 : ℤ) * x 1 + (-60 : ℤ) * x 2 + (-18 : ℤ) * x 3 + (16 : ℤ) * x 5 + (-12 : ℤ) * x 7 + (9 : ℤ) * x 21 + (18 : ℤ) * x 25 + (60 : ℤ) * x 26 + (98 : ℤ) * x 27 + (135 : ℤ) * x 28 := by
  have r0 := rank5_0128 x h
  have r1 := rank5_0156 x h
  have r2 := rank_113 x h
  have r3 := rank_115 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank5_0793 x h
  have r7 := rank5_0952 x h
  linear_combination 6 * r0 + 1 * r1 + 3 * r2 + 3 * r3 + 3 * r4 + 1 * r5 + 3 * r6 + 2 * r7

theorem cut5_0971 (x : Coord) (h : Valid x) : (257330 : ℤ) ≤ (-191 : ℤ) * x 0 + (-133 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-29 : ℤ) * x 3 + (-16 : ℤ) * x 7 + (-22 : ℤ) * x 16 + (26 : ℤ) * x 21 + (30 : ℤ) * x 25 + (86 : ℤ) * x 26 + (133 : ℤ) * x 27 + (191 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0196 x h
  have r2 := rank5_0285 x h
  have r3 := rank5_0395 x h
  have r4 := rank5_0588 x h
  have r5 := rank5_0791 x h
  have r6 := rank_191 x h
  linear_combination 6 * r0 + 1 * r1 + 9 * r2 + 1 * r3 + 1 * r4 + 10 * r5 + 1 * r6

theorem cut5_0972 (x : Coord) (h : Valid x) : (257456 : ℤ) ≤ (-191 : ℤ) * x 0 + (-133 : ℤ) * x 1 + (-76 : ℤ) * x 2 + (-29 : ℤ) * x 3 + (-15 : ℤ) * x 7 + (-22 : ℤ) * x 16 + (26 : ℤ) * x 21 + (30 : ℤ) * x 25 + (86 : ℤ) * x 26 + (133 : ℤ) * x 27 + (191 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0196 x h
  have r2 := rank5_0285 x h
  have r3 := rank5_0396 x h
  have r4 := rank5_0588 x h
  have r5 := rank5_0791 x h
  have r6 := rank_191 x h
  linear_combination 6 * r0 + 1 * r1 + 9 * r2 + 1 * r3 + 1 * r4 + 10 * r5 + 1 * r6

theorem cut5_0973 (x : Coord) (h : Valid x) : (474802 : ℤ) ≤ (-360 : ℤ) * x 0 + (-256 : ℤ) * x 1 + (-152 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (-41 : ℤ) * x 7 + (37 : ℤ) * x 9 + (32 : ℤ) * x 21 + (55 : ℤ) * x 25 + (156 : ℤ) * x 26 + (240 : ℤ) * x 27 + (341 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank_123 x h
  have r6 := rank_163 x h
  have r7 := rank_165 x h
  have r8 := rank5_0804 x h
  have r9 := rank5_0834 x h
  have r10 := rank5_1053 x h
  linear_combination 6 * r0 + 4 * r1 + 3 * r2 + 14 * r3 + 1 * r4 + 4 * r5 + 1 * r6 + 12 * r7 + 3 * r8 + 3 * r9 + 1 * r10

theorem cut5_0974 (x : Coord) (h : Valid x) : (412853 : ℤ) ≤ (-314 : ℤ) * x 0 + (-224 : ℤ) * x 1 + (-135 : ℤ) * x 2 + (-45 : ℤ) * x 3 + (-32 : ℤ) * x 7 + (34 : ℤ) * x 9 + (32 : ℤ) * x 21 + (45 : ℤ) * x 25 + (135 : ℤ) * x 26 + (207 : ℤ) * x 27 + (297 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0198 x h
  have r3 := rank_113 x h
  have r4 := rank_124 x h
  have r5 := rank_165 x h
  have r6 := rank5_0806 x h
  have r7 := rank5_1055 x h
  linear_combination 6 * r0 + 4 * r1 + 1 * r2 + 15 * r3 + 1 * r4 + 13 * r5 + 4 * r6 + 1 * r7

theorem cut5_0975 (x : Coord) (h : Valid x) : (474596 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-62 : ℤ) * x 3 + (20 : ℤ) * x 7 + (17 : ℤ) * x 18 + (11 : ℤ) * x 21 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_141 x h
  have r5 := rank_177 x h
  have r6 := rank_178 x h
  have r7 := rank_181 x h
  linear_combination 6 * r0 + 7 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 2 * r5 + 5 * r6 + 5 * r7

theorem cut5_0976 (x : Coord) (h : Valid x) : (472260 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (-5 : ℤ) * x 4 + (-37 : ℤ) * x 7 + (-27 : ℤ) * x 21 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_144 x h
  have r5 := rank_185 x h
  have r6 := rank_189 x h
  linear_combination 6 * r0 + 7 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 5 * r5 + 7 * r6

theorem cut5_0977 (x : Coord) (h : Valid x) : (479593 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-62 : ℤ) * x 3 + (20 : ℤ) * x 7 + (17 : ℤ) * x 18 + (-27 : ℤ) * x 21 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_141 x h
  have r5 := rank_177 x h
  have r6 := rank_178 x h
  have r7 := rank_181 x h
  linear_combination 6 * r0 + 7 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 2 * r5 + 5 * r6 + 5 * r7

theorem cut5_0978 (x : Coord) (h : Valid x) : (472260 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (27 : ℤ) * x 7 + (37 : ℤ) * x 21 + (5 : ℤ) * x 24 + (52 : ℤ) * x 25 + (137 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_146 x h
  have r5 := rank_174 x h
  have r6 := rank_176 x h
  linear_combination 6 * r0 + 7 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 5 * r5 + 7 * r6

theorem cut5_0979 (x : Coord) (h : Valid x) : (479593 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-17 : ℤ) * x 10 + (-20 : ℤ) * x 21 + (62 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_141 x h
  have r5 := rank_175 x h
  have r6 := rank_187 x h
  have r7 := rank_191 x h
  linear_combination 6 * r0 + 7 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 2 * r5 + 5 * r6 + 5 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
