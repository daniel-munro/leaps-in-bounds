/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank085
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank090
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank128
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1500 (x : Coord) (h : Valid x) : (2068312 : ℤ) ≤ (-1496 : ℤ) * x 0 + (-1038 : ℤ) * x 1 + (-642 : ℤ) * x 2 + (-221 : ℤ) * x 3 + (-144 : ℤ) * x 5 + (-120 : ℤ) * x 7 + (218 : ℤ) * x 21 + (262 : ℤ) * x 25 + (647 : ℤ) * x 26 + (1038 : ℤ) * x 27 + (1496 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank_101 x h
  have r2 := rank5_0285 x h
  have r3 := rank5_0338 x h
  have r4 := rank_118 x h
  have r5 := rank5_0746 x h
  have r6 := rank5_0776 x h
  have r7 := rank5_0777 x h
  have r8 := rank5_0796 x h
  have r9 := rank_180 x h
  have r10 := rank5_0978 x h
  have r11 := rank5_1048 x h
  linear_combination 37 * r0 + 12 * r1 + 57 * r2 + 4 * r3 + 27 * r4 + 5 * r5 + 5 * r6 + 52 * r7 + 10 * r8 + 12 * r9 + 4 * r10 + 4 * r11

theorem cut5_1501 (x : Coord) (h : Valid x) : (1563669 : ℤ) ≤ (-1211 : ℤ) * x 0 + (-865 : ℤ) * x 1 + (-519 : ℤ) * x 2 + (-178 : ℤ) * x 3 + (63 : ℤ) * x 7 + (65 : ℤ) * x 20 + (49 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (789 : ℤ) * x 27 + (1135 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0197 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0560 x h
  have r5 := rank5_0563 x h
  have r6 := rank_173 x h
  have r7 := rank_181 x h
  have r8 := rank5_1050 x h
  linear_combination 37 * r0 + 5 * r1 + 17 * r2 + 56 * r3 + 5 * r4 + 15 * r5 + 28 * r6 + 5 * r7 + 5 * r8

theorem cut5_1502 (x : Coord) (h : Valid x) : (3353149 : ℤ) ≤ (-2654 : ℤ) * x 0 + (-1884 : ℤ) * x 1 + (-1133 : ℤ) * x 2 + (-363 : ℤ) * x 3 + (152 : ℤ) * x 7 + (203 : ℤ) * x 16 + (211 : ℤ) * x 21 + (344 : ℤ) * x 25 + (993 : ℤ) * x 26 + (1690 : ℤ) * x 27 + (2441 : ℤ) * x 28 := by
  have r0 := rank5_0025 x h
  have r1 := rank5_0143 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank5_0618 x h
  have r6 := rank5_0673 x h
  have r7 := rank5_0767 x h
  have r8 := rank5_0903 x h
  linear_combination 38 * r0 + 51 * r1 + 8 * r2 + 34 * r3 + 121 * r4 + 19 * r5 + 22 * r6 + 73 * r7 + 19 * r8

theorem cut5_1503 (x : Coord) (h : Valid x) : (17216797 : ℤ) ≤ (-13284 : ℤ) * x 0 + (-9424 : ℤ) * x 1 + (-5564 : ℤ) * x 2 + (-1707 : ℤ) * x 3 + (645 : ℤ) * x 7 + (-965 : ℤ) * x 14 + (1217 : ℤ) * x 21 + (1936 : ℤ) * x 25 + (5564 : ℤ) * x 26 + (8861 : ℤ) * x 27 + (12721 : ℤ) * x 28 := by
  have r0 := rank5_0037 x h
  have r1 := rank_095 x h
  have r2 := rank5_0149 x h
  have r3 := rank5_0169 x h
  have r4 := rank5_0173 x h
  have r5 := rank_112 x h
  have r6 := rank5_0284 x h
  have r7 := rank_127 x h
  have r8 := rank5_0448 x h
  have r9 := rank5_0677 x h
  have r10 := rank_180 x h
  have r11 := rank_191 x h
  have r12 := rank5_0945 x h
  have r13 := rank5_0991 x h
  have r14 := rank5_1055 x h
  linear_combination 38 * r0 + 28 * r1 + 38 * r2 + 371 * r3 + 38 * r4 + 181 * r5 + 38 * r6 + 525 * r7 + 38 * r8 + 223 * r9 + 142 * r10 + 194 * r11 + 35 * r12 + 3 * r13 + 38 * r14

theorem cut5_1504 (x : Coord) (h : Valid x) : (4639811 : ℤ) ≤ (-3467 : ℤ) * x 0 + (-2566 : ℤ) * x 1 + (-1494 : ℤ) * x 2 + (-483 : ℤ) * x 3 + (24 : ℤ) * x 7 + (-214 : ℤ) * x 13 + (481 : ℤ) * x 21 + (534 : ℤ) * x 25 + (1323 : ℤ) * x 26 + (2395 : ℤ) * x 27 + (3467 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_120 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank5_0936 x h
  have r8 := rank5_0938 x h
  have r9 := rank5_0979 x h
  linear_combination 38 * r0 + 64 * r1 + 51 * r2 + 47 * r3 + 171 * r4 + 13 * r5 + 40 * r6 + 38 * r7 + 13 * r8 + 61 * r9

theorem cut5_1505 (x : Coord) (h : Valid x) : (4661870 : ℤ) ≤ (-3638 : ℤ) * x 0 + (-2566 : ℤ) * x 1 + (-1494 : ℤ) * x 2 + (-483 : ℤ) * x 3 + (195 : ℤ) * x 7 + (-214 : ℤ) * x 13 + (481 : ℤ) * x 21 + (534 : ℤ) * x 25 + (1323 : ℤ) * x 26 + (2395 : ℤ) * x 27 + (3467 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank5_0936 x h
  have r8 := rank5_0938 x h
  have r9 := rank5_0979 x h
  linear_combination 38 * r0 + 64 * r1 + 51 * r2 + 47 * r3 + 171 * r4 + 13 * r5 + 40 * r6 + 38 * r7 + 13 * r8 + 61 * r9

theorem cut5_1506 (x : Coord) (h : Valid x) : (4684100 : ℤ) ≤ (-3638 : ℤ) * x 0 + (-2566 : ℤ) * x 1 + (-1494 : ℤ) * x 2 + (-483 : ℤ) * x 3 + (195 : ℤ) * x 7 + (-214 : ℤ) * x 13 + (310 : ℤ) * x 21 + (534 : ℤ) * x 25 + (1494 : ℤ) * x 26 + (2395 : ℤ) * x 27 + (3467 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank5_0936 x h
  have r8 := rank5_0938 x h
  have r9 := rank5_0979 x h
  linear_combination 38 * r0 + 64 * r1 + 51 * r2 + 47 * r3 + 171 * r4 + 13 * r5 + 40 * r6 + 38 * r7 + 13 * r8 + 61 * r9

theorem cut5_1507 (x : Coord) (h : Valid x) : (4041796 : ℤ) ≤ (-3044 : ℤ) * x 0 + (-2100 : ℤ) * x 1 + (-1177 : ℤ) * x 2 + (-358 : ℤ) * x 3 + (-252 : ℤ) * x 7 + (-273 : ℤ) * x 13 + (243 : ℤ) * x 21 + (452 : ℤ) * x 25 + (1323 : ℤ) * x 26 + (2121 : ℤ) * x 27 + (3065 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank5_0170 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank5_0649 x h
  have r6 := rank5_0651 x h
  have r7 := rank5_0675 x h
  have r8 := rank5_0936 x h
  have r9 := rank5_0977 x h
  have r10 := rank5_0978 x h
  have r11 := rank5_1013 x h
  linear_combination 38 * r0 + 77 * r1 + 22 * r2 + 53 * r3 + 125 * r4 + 5 * r5 + 16 * r6 + 42 * r7 + 22 * r8 + 16 * r9 + 35 * r10 + 21 * r11

theorem cut5_1508 (x : Coord) (h : Valid x) : (4057796 : ℤ) ≤ (-3044 : ℤ) * x 0 + (-2100 : ℤ) * x 1 + (-1177 : ℤ) * x 2 + (-358 : ℤ) * x 3 + (-252 : ℤ) * x 7 + (-273 : ℤ) * x 13 + (118 : ℤ) * x 21 + (452 : ℤ) * x 25 + (1323 : ℤ) * x 26 + (2246 : ℤ) * x 27 + (3065 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank5_0170 x h
  have r3 := rank_113 x h
  have r4 := rank5_0458 x h
  have r5 := rank5_0649 x h
  have r6 := rank5_0651 x h
  have r7 := rank5_0675 x h
  have r8 := rank5_0936 x h
  have r9 := rank5_0977 x h
  have r10 := rank5_0978 x h
  have r11 := rank5_1013 x h
  linear_combination 38 * r0 + 77 * r1 + 22 * r2 + 53 * r3 + 125 * r4 + 5 * r5 + 16 * r6 + 42 * r7 + 22 * r8 + 16 * r9 + 35 * r10 + 21 * r11

theorem cut5_1509 (x : Coord) (h : Valid x) : (3196557 : ℤ) ≤ (-2398 : ℤ) * x 0 + (-1686 : ℤ) * x 1 + (-992 : ℤ) * x 2 + (-356 : ℤ) * x 3 + (-191 : ℤ) * x 7 + (171 : ℤ) * x 21 + (234 : ℤ) * x 23 + (356 : ℤ) * x 25 + (974 : ℤ) * x 26 + (1591 : ℤ) * x 27 + (2297 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0125 x h
  have r2 := rank5_0131 x h
  have r3 := rank_113 x h
  have r4 := rank5_0323 x h
  have r5 := rank5_0324 x h
  have r6 := rank_119 x h
  have r7 := rank5_0593 x h
  have r8 := rank5_0753 x h
  have r9 := rank_165 x h
  have r10 := rank_180 x h
  have r11 := rank5_1026 x h
  have r12 := rank5_1055 x h
  linear_combination 38 * r0 + 33 * r1 + 6 * r2 + 97 * r3 + 5 * r4 + 5 * r5 + 18 * r6 + 19 * r7 + 76 * r8 + 38 * r9 + 11 * r10 + 5 * r11 + 5 * r12

theorem cut5_1510 (x : Coord) (h : Valid x) : (4013136 : ℤ) ≤ (-2951 : ℤ) * x 0 + (-2037 : ℤ) * x 1 + (-1273 : ℤ) * x 2 + (-458 : ℤ) * x 3 + (-218 : ℤ) * x 7 + (-297 : ℤ) * x 21 + (268 : ℤ) * x 23 + (420 : ℤ) * x 25 + (1273 : ℤ) * x 26 + (2187 : ℤ) * x 27 + (3086 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0074 x h
  have r2 := rank5_0128 x h
  have r3 := rank5_0159 x h
  have r4 := rank_115 x h
  have r5 := rank5_0360 x h
  have r6 := rank_133 x h
  have r7 := rank_148 x h
  have r8 := rank5_0862 x h
  have r9 := rank_180 x h
  have r10 := rank_198 x h
  have r11 := rank5_0951 x h
  have r12 := rank5_0960 x h
  linear_combination 38 * r0 + 46 * r1 + 15 * r2 + 15 * r3 + 25 * r4 + 15 * r5 + 150 * r6 + 52 * r7 + 40 * r8 + 15 * r9 + 15 * r10 + 16 * r11 + 15 * r12

theorem cut5_1511 (x : Coord) (h : Valid x) : (15283551 : ℤ) ≤ (-11543 : ℤ) * x 0 + (-8119 : ℤ) * x 1 + (-4894 : ℤ) * x 2 + (-1776 : ℤ) * x 3 + (-630 : ℤ) * x 7 + (414 : ℤ) * x 21 + (2064 : ℤ) * x 22 + (1560 : ℤ) * x 25 + (4464 : ℤ) * x 26 + (7518 : ℤ) * x 27 + (10942 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0182 x h
  have r2 := rank_104 x h
  have r3 := rank5_0184 x h
  have r4 := rank5_0232 x h
  have r5 := rank5_0233 x h
  have r6 := rank5_0554 x h
  have r7 := rank5_0561 x h
  have r8 := rank5_0592 x h
  have r9 := rank5_0593 x h
  have r10 := rank5_0686 x h
  have r11 := rank_181 x h
  have r12 := rank5_1029 x h
  linear_combination 38 * r0 + 200 * r1 + 206 * r2 + 10 * r3 + 214 * r4 + 216 * r5 + 80 * r6 + 10 * r7 + 199 * r8 + 81 * r9 + 152 * r10 + 216 * r11 + 90 * r12

theorem cut5_1512 (x : Coord) (h : Valid x) : (23881459 : ℤ) ≤ (-18267 : ℤ) * x 0 + (-12455 : ℤ) * x 1 + (-7582 : ℤ) * x 2 + (-1822 : ℤ) * x 3 + (-1262 : ℤ) * x 7 + (1070 : ℤ) * x 21 + (-2450 : ℤ) * x 23 + (2496 : ℤ) * x 25 + (7672 : ℤ) * x 26 + (13394 : ℤ) * x 27 + (19206 : ℤ) * x 28 := by
  have r0 := rank5_0135 x h
  have r1 := rank5_0137 x h
  have r2 := rank5_0138 x h
  have r3 := rank5_0252 x h
  have r4 := rank_113 x h
  have r5 := rank5_0365 x h
  have r6 := rank5_0369 x h
  have r7 := rank5_0410 x h
  have r8 := rank5_0413 x h
  have r9 := rank5_0651 x h
  have r10 := rank5_0666 x h
  have r11 := rank_157 x h
  have r12 := rank5_0843 x h
  have r13 := rank5_0951 x h
  have r14 := rank5_1048 x h
  linear_combination 38 * r0 + 453 * r1 + 481 * r2 + 240 * r3 + 418 * r4 + 38 * r5 + 26 * r6 + 38 * r7 + 52 * r8 + 38 * r9 + 410 * r10 + 240 * r11 + 38 * r12 + 332 * r13 + 64 * r14

theorem cut5_1513 (x : Coord) (h : Valid x) : (2069228 : ℤ) ≤ (-1986 : ℤ) * x 0 + (-1308 : ℤ) * x 1 + (-630 : ℤ) * x 2 + (19 : ℤ) * x 3 + (460 : ℤ) * x 4 + (-130 : ℤ) * x 7 + (54 : ℤ) * x 21 + (-48 : ℤ) * x 25 + (557 : ℤ) * x 26 + (1167 : ℤ) * x 27 + (1845 : ℤ) * x 28 := by
  have r0 := rank5_0009 x h
  have r1 := rank5_0010 x h
  have r2 := rank5_0070 x h
  have r3 := rank5_0156 x h
  have r4 := rank5_0159 x h
  have r5 := rank_098 x h
  have r6 := rank5_0327 x h
  have r7 := rank5_0600 x h
  have r8 := rank5_0892 x h
  have r9 := rank5_0893 x h
  linear_combination 39 * r0 + 34 * r1 + 42 * r2 + 22 * r3 + 9 * r4 + 25 * r5 + 66 * r6 + 68 * r7 + 5 * r8 + 29 * r9

theorem cut5_1514 (x : Coord) (h : Valid x) : (4920034 : ℤ) ≤ (-3810 : ℤ) * x 0 + (-2688 : ℤ) * x 1 + (-1597 : ℤ) * x 2 + (-602 : ℤ) * x 3 + (5 : ℤ) * x 7 + (269 : ℤ) * x 15 + (374 : ℤ) * x 21 + (561 : ℤ) * x 25 + (1405 : ℤ) * x 26 + (2496 : ℤ) * x 27 + (3587 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank5_0246 x h
  have r5 := rank_113 x h
  have r6 := rank_121 x h
  have r7 := rank5_0593 x h
  have r8 := rank5_0720 x h
  have r9 := rank5_0721 x h
  have r10 := rank5_0881 x h
  have r11 := rank5_0960 x h
  have r12 := rank5_0982 x h
  linear_combination 39 * r0 + 72 * r1 + 39 * r2 + 2 * r3 + 31 * r4 + 28 * r5 + 161 * r6 + 31 * r7 + 31 * r8 + 31 * r9 + 41 * r10 + 24 * r11 + 31 * r12

theorem cut5_1515 (x : Coord) (h : Valid x) : (10483566 : ℤ) ≤ (-8067 : ℤ) * x 0 + (-5719 : ℤ) * x 1 + (-3405 : ℤ) * x 2 + (-1159 : ℤ) * x 3 + (171 : ℤ) * x 7 + (-253 : ℤ) * x 19 + (974 : ℤ) * x 21 + (1174 : ℤ) * x 25 + (3080 : ℤ) * x 26 + (5428 : ℤ) * x 27 + (7776 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank_121 x h
  have r7 := rank_157 x h
  have r8 := rank5_0853 x h
  have r9 := rank_175 x h
  have r10 := rank_181 x h
  have r11 := rank5_1051 x h
  linear_combination 39 * r0 + 36 * r1 + 136 * r2 + 102 * r3 + 113 * r4 + 34 * r5 + 325 * r6 + 117 * r7 + 34 * r8 + 102 * r9 + 102 * r10 + 34 * r11

theorem cut5_1516 (x : Coord) (h : Valid x) : (28823759 : ℤ) ≤ (-21740 : ℤ) * x 0 + (-15292 : ℤ) * x 1 + (-8844 : ℤ) * x 2 + (-3164 : ℤ) * x 3 + (1054 : ℤ) * x 7 + (-2687 : ℤ) * x 8 + (2194 : ℤ) * x 21 + (3356 : ℤ) * x 25 + (9215 : ℤ) * x 26 + (14730 : ℤ) * x 27 + (21178 : ℤ) * x 28 := by
  have r0 := rank5_0046 x h
  have r1 := rank5_0099 x h
  have r2 := rank5_0156 x h
  have r3 := rank_100 x h
  have r4 := rank5_0193 x h
  have r5 := rank5_0292 x h
  have r6 := rank5_0335 x h
  have r7 := rank_127 x h
  have r8 := rank5_0581 x h
  have r9 := rank5_0641 x h
  have r10 := rank5_0648 x h
  have r11 := rank5_0650 x h
  have r12 := rank_180 x h
  have r13 := rank5_0984 x h
  have r14 := rank5_1055 x h
  linear_combination 39 * r0 + 170 * r1 + 417 * r2 + 115 * r3 + 94 * r4 + 381 * r5 + 38 * r6 + 911 * r7 + 22 * r8 + 72 * r9 + 239 * r10 + 38 * r11 + 175 * r12 + 419 * r13 + 94 * r14

theorem cut5_1517 (x : Coord) (h : Valid x) : (7717571 : ℤ) ≤ (-5941 : ℤ) * x 0 + (-4199 : ℤ) * x 1 + (-2505 : ℤ) * x 2 + (-952 : ℤ) * x 3 + (-60 : ℤ) * x 7 + (751 : ℤ) * x 14 + (-214 : ℤ) * x 21 + (871 : ℤ) * x 25 + (2457 : ℤ) * x 26 + (4105 : ℤ) * x 27 + (5687 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0147 x h
  have r2 := rank_098 x h
  have r3 := rank_099 x h
  have r4 := rank5_0234 x h
  have r5 := rank5_0242 x h
  have r6 := rank5_0491 x h
  have r7 := rank5_0597 x h
  have r8 := rank5_0602 x h
  have r9 := rank5_0703 x h
  have r10 := rank5_0878 x h
  have r11 := rank5_0924 x h
  have r12 := rank5_0955 x h
  linear_combination 39 * r0 + 84 * r1 + 41 * r2 + 40 * r3 + 6 * r4 + 160 * r5 + 176 * r6 + 85 * r7 + 3 * r8 + 105 * r9 + 81 * r10 + 3 * r11 + 48 * r12

theorem cut5_1518 (x : Coord) (h : Valid x) : (9932528 : ℤ) ≤ (-7692 : ℤ) * x 0 + (-5460 : ℤ) * x 1 + (-3228 : ℤ) * x 2 + (-1123 : ℤ) * x 3 + (193 : ℤ) * x 7 + (69 : ℤ) * x 16 + (905 : ℤ) * x 21 + (996 : ℤ) * x 25 + (2891 : ℤ) * x 26 + (5123 : ℤ) * x 27 + (7326 : ℤ) * x 28 := by
  have r0 := rank5_0025 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_115 x h
  have r6 := rank_121 x h
  have r7 := rank_148 x h
  have r8 := rank_168 x h
  have r9 := rank_175 x h
  have r10 := rank_181 x h
  have r11 := rank5_1051 x h
  linear_combination 40 * r0 + 16 * r1 + 116 * r2 + 127 * r3 + 88 * r4 + 29 * r5 + 337 * r6 + 120 * r7 + 29 * r8 + 58 * r9 + 127 * r10 + 29 * r11

theorem cut5_1519 (x : Coord) (h : Valid x) : (9935761 : ℤ) ≤ (-7355 : ℤ) * x 0 + (-5123 : ℤ) * x 1 + (-2891 : ℤ) * x 2 + (-996 : ℤ) * x 3 + (-1025 : ℤ) * x 7 + (-189 : ℤ) * x 12 + (630 : ℤ) * x 21 + (1243 : ℤ) * x 25 + (3228 : ℤ) * x 26 + (5123 : ℤ) * x 27 + (7355 : ℤ) * x 28 := by
  have r0 := rank5_0040 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank_123 x h
  have r7 := rank5_0724 x h
  have r8 := rank_177 x h
  have r9 := rank_191 x h
  have r10 := rank5_1055 x h
  linear_combination 40 * r0 + 16 * r1 + 87 * r2 + 156 * r3 + 88 * r4 + 29 * r5 + 337 * r6 + 120 * r7 + 87 * r8 + 127 * r9 + 29 * r10


end LeapsInBounds.Proofs.Golomb586Case5Direct
