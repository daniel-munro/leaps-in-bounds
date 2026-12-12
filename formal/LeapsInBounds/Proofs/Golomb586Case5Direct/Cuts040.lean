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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank085
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank113
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank124
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank128
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0800 (x : Coord) (h : Valid x) : (4106295 : ℤ) ≤ (-3045 : ℤ) * x 0 + (-2119 : ℤ) * x 1 + (-1193 : ℤ) * x 2 + (-463 : ℤ) * x 3 + (-378 : ℤ) * x 7 + (148 : ℤ) * x 18 + (-62 : ℤ) * x 21 + (433 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2280 : ℤ) * x 27 + (3045 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0458 x h
  have r6 := rank_142 x h
  have r7 := rank_144 x h
  have r8 := rank_177 x h
  have r9 := rank5_0893 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 161 * r5 + 10 * r6 + 35 * r7 + 68 * r8 + 35 * r9

theorem cut5_0801 (x : Coord) (h : Valid x) : (4147994 : ℤ) ≤ (-3045 : ℤ) * x 0 + (-2119 : ℤ) * x 1 + (-1354 : ℤ) * x 2 + (-463 : ℤ) * x 3 + (-217 : ℤ) * x 7 + (148 : ℤ) * x 18 + (-223 : ℤ) * x 21 + (433 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2280 : ℤ) * x 27 + (3206 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_142 x h
  have r7 := rank_144 x h
  have r8 := rank_177 x h
  have r9 := rank5_0893 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 161 * r5 + 10 * r6 + 35 * r7 + 68 * r8 + 35 * r9

theorem cut5_0802 (x : Coord) (h : Valid x) : (4219412 : ℤ) ≤ (-3045 : ℤ) * x 0 + (-2119 : ℤ) * x 1 + (-1354 : ℤ) * x 2 + (-531 : ℤ) * x 3 + (-217 : ℤ) * x 7 + (-335 : ℤ) * x 21 + (225 : ℤ) * x 24 + (536 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2280 : ℤ) * x 27 + (3206 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank5_0200 x h
  have r3 := rank5_0201 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_146 x h
  have r7 := rank_148 x h
  have r8 := rank5_0949 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 161 * r5 + 10 * r6 + 35 * r7 + 103 * r8

theorem cut5_0803 (x : Coord) (h : Valid x) : (3650773 : ℤ) ≤ (-2722 : ℤ) * x 0 + (-1908 : ℤ) * x 1 + (-1186 : ℤ) * x 2 + (-407 : ℤ) * x 3 + (-198 : ℤ) * x 7 + (246 : ℤ) * x 13 + (-237 : ℤ) * x 21 + (412 : ℤ) * x 25 + (1186 : ℤ) * x 26 + (2000 : ℤ) * x 27 + (2814 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0471 x h
  have r6 := rank5_0488 x h
  have r7 := rank_142 x h
  have r8 := rank_158 x h
  have r9 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 16 * r2 + 82 * r3 + 18 * r4 + 92 * r5 + 62 * r6 + 10 * r7 + 35 * r8 + 82 * r9

theorem cut5_0804 (x : Coord) (h : Valid x) : (3626221 : ℤ) ≤ (-2660 : ℤ) * x 0 + (-1846 : ℤ) * x 1 + (-1186 : ℤ) * x 2 + (-407 : ℤ) * x 3 + (-168 : ℤ) * x 7 + (92 : ℤ) * x 18 + (-237 : ℤ) * x 21 + (412 : ℤ) * x 25 + (1186 : ℤ) * x 26 + (2000 : ℤ) * x 27 + (2814 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_142 x h
  have r7 := rank_158 x h
  have r8 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 16 * r2 + 82 * r3 + 18 * r4 + 154 * r5 + 10 * r6 + 35 * r7 + 82 * r8

theorem cut5_0805 (x : Coord) (h : Valid x) : (3583505 : ℤ) ≤ (-2702 : ℤ) * x 0 + (-1920 : ℤ) * x 1 + (-1138 : ℤ) * x 2 + (-477 : ℤ) * x 3 + (150 : ℤ) * x 7 + (-335 : ℤ) * x 21 + (225 : ℤ) * x 24 + (437 : ℤ) * x 25 + (1138 : ℤ) * x 26 + (1920 : ℤ) * x 27 + (2702 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank5_0200 x h
  have r3 := rank5_0201 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_139 x h
  have r7 := rank_147 x h
  have r8 := rank_149 x h
  have r9 := rank5_0949 x h
  linear_combination 5 * r0 + 5 * r1 + 18 * r2 + 76 * r3 + 14 * r4 + 107 * r5 + 45 * r6 + 10 * r7 + 35 * r8 + 76 * r9

theorem cut5_0806 (x : Coord) (h : Valid x) : (2695387 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (168 : ℤ) * x 7 + (10 : ℤ) * x 10 + (-183 : ℤ) * x 21 + (308 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 5 * r1 + 72 * r2 + 12 * r3 + 116 * r4 + 35 * r5 + 58 * r6

theorem cut5_0807 (x : Coord) (h : Valid x) : (3150903 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-215 : ℤ) * x 7 + (-79 : ℤ) * x 11 + (87 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1637 : ℤ) * x 27 + (2355 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 5 * r1 + 76 * r2 + 10 * r3 + 26 * r4 + 123 * r5 + 35 * r6 + 69 * r7 + 10 * r8

theorem cut5_0808 (x : Coord) (h : Valid x) : (3137130 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-255 : ℤ) * x 3 + (-294 : ℤ) * x 7 + (-95 : ℤ) * x 16 + (113 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1637 : ℤ) * x 27 + (2355 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_101 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0433 x h
  have r6 := rank_123 x h
  have r7 := rank_148 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  linear_combination 5 * r0 + 5 * r1 + 76 * r2 + 10 * r3 + 26 * r4 + 69 * r5 + 54 * r6 + 35 * r7 + 69 * r8 + 10 * r9

theorem cut5_0809 (x : Coord) (h : Valid x) : (3709341 : ℤ) ≤ (-2725 : ℤ) * x 0 + (-1893 : ℤ) * x 1 + (-1204 : ℤ) * x 2 + (-399 : ℤ) * x 3 + (-320 : ℤ) * x 7 + (12 : ℤ) * x 21 + (390 : ℤ) * x 22 + (394 : ℤ) * x 25 + (1153 : ℤ) * x 26 + (1880 : ℤ) * x 27 + (2712 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_094 x h
  have r2 := rank_104 x h
  have r3 := rank5_0232 x h
  have r4 := rank5_0239 x h
  have r5 := rank5_0240 x h
  have r6 := rank_133 x h
  have r7 := rank5_0561 x h
  have r8 := rank5_0685 x h
  have r9 := rank5_0803 x h
  have r10 := rank_180 x h
  have r11 := rank5_0887 x h
  have r12 := rank5_0993 x h
  have r13 := rank5_1024 x h
  linear_combination 5 * r0 + 6 * r1 + 100 * r2 + 51 * r3 + 26 * r4 + 5 * r5 + 74 * r6 + 5 * r7 + 22 * r8 + 69 * r9 + 26 * r10 + 5 * r11 + 17 * r12 + 5 * r13

theorem cut5_0810 (x : Coord) (h : Valid x) : (3216083 : ℤ) ≤ (-2390 : ℤ) * x 0 + (-1666 : ℤ) * x 1 + (-942 : ℤ) * x 2 + (-357 : ℤ) * x 3 + (-317 : ℤ) * x 7 + (122 : ℤ) * x 18 + (76 : ℤ) * x 21 + (347 : ℤ) * x 25 + (1071 : ℤ) * x 26 + (1666 : ℤ) * x 27 + (2390 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0411 x h
  have r5 := rank5_0438 x h
  have r6 := rank_123 x h
  have r7 := rank_142 x h
  have r8 := rank_144 x h
  have r9 := rank_177 x h
  have r10 := rank5_0897 x h
  linear_combination 5 * r0 + 6 * r1 + 82 * r2 + 23 * r3 + 5 * r4 + 10 * r5 + 114 * r6 + 20 * r7 + 15 * r8 + 67 * r9 + 15 * r10

theorem cut5_0811 (x : Coord) (h : Valid x) : (998665 : ℤ) ≤ (-783 : ℤ) * x 0 + (-555 : ℤ) * x 1 + (-327 : ℤ) * x 2 + (-114 : ℤ) * x 3 + (74 : ℤ) * x 7 + (63 : ℤ) * x 19 + (-84 : ℤ) * x 21 + (99 : ℤ) * x 25 + (327 : ℤ) * x 26 + (536 : ℤ) * x 27 + (764 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_138 x h
  have r5 := rank_147 x h
  have r6 := rank_149 x h
  have r7 := rank5_0772 x h
  have r8 := rank_165 x h
  linear_combination 5 * r0 + 26 * r1 + 1 * r2 + 43 * r3 + 5 * r4 + 5 * r5 + 10 * r6 + 5 * r7 + 14 * r8

theorem cut5_0812 (x : Coord) (h : Valid x) : (2317888 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (60 : ℤ) * x 7 + (-122 : ℤ) * x 21 + (98 : ℤ) * x 22 + (237 : ℤ) * x 25 + (751 : ℤ) * x 26 + (1247 : ℤ) * x 27 + (1761 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_097 x h
  have r2 := rank5_0182 x h
  have r3 := rank_104 x h
  have r4 := rank5_0238 x h
  have r5 := rank_136 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  linear_combination 5 * r0 + 1 * r1 + 5 * r2 + 57 * r3 + 18 * r4 + 89 * r5 + 5 * r6 + 20 * r7 + 57 * r8

theorem cut5_0813 (x : Coord) (h : Valid x) : (329184 : ℤ) ≤ (-267 : ℤ) * x 0 + (-185 : ℤ) * x 1 + (-103 : ℤ) * x 2 + (-31 : ℤ) * x 3 + (20 : ℤ) * x 4 + (6 : ℤ) * x 7 + (-21 : ℤ) * x 21 + (26 : ℤ) * x 25 + (103 : ℤ) * x 26 + (185 : ℤ) * x 27 + (267 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_097 x h
  have r2 := rank5_0201 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_139 x h
  have r6 := rank_147 x h
  have r7 := rank_173 x h
  have r8 := rank5_0949 x h
  linear_combination 5 * r0 + 4 * r1 + 5 * r2 + 4 * r3 + 7 * r4 + 5 * r5 + 5 * r6 + 1 * r7 + 5 * r8

theorem cut5_0814 (x : Coord) (h : Valid x) : (2315993 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (60 : ℤ) * x 7 + (-123 : ℤ) * x 21 + (117 : ℤ) * x 22 + (237 : ℤ) * x 25 + (733 : ℤ) * x 26 + (1247 : ℤ) * x 27 + (1761 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0182 x h
  have r2 := rank_104 x h
  have r3 := rank5_0203 x h
  have r4 := rank5_0232 x h
  have r5 := rank_136 x h
  have r6 := rank_142 x h
  have r7 := rank_144 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  linear_combination 5 * r0 + 6 * r1 + 56 * r2 + 1 * r3 + 18 * r4 + 89 * r5 + 5 * r6 + 1 * r7 + 19 * r8 + 57 * r9

theorem cut5_0815 (x : Coord) (h : Valid x) : (2325417 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-256 : ℤ) * x 3 + (58 : ℤ) * x 7 + (-122 : ℤ) * x 21 + (137 : ℤ) * x 22 + (237 : ℤ) * x 25 + (733 : ℤ) * x 26 + (1247 : ℤ) * x 27 + (1761 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0182 x h
  have r2 := rank_104 x h
  have r3 := rank5_0233 x h
  have r4 := rank_136 x h
  have r5 := rank_142 x h
  have r6 := rank_144 x h
  have r7 := rank_148 x h
  have r8 := rank5_0685 x h
  have r9 := rank_177 x h
  have r10 := rank_181 x h
  have r11 := rank5_0904 x h
  linear_combination 5 * r0 + 6 * r1 + 57 * r2 + 18 * r3 + 89 * r4 + 5 * r5 + 1 * r6 + 18 * r7 + 1 * r8 + 38 * r9 + 18 * r10 + 1 * r11

theorem cut5_0816 (x : Coord) (h : Valid x) : (1986111 : ℤ) ≤ (-1499 : ℤ) * x 0 + (-1065 : ℤ) * x 1 + (-631 : ℤ) * x 2 + (-264 : ℤ) * x 3 + (85 : ℤ) * x 7 + (-174 : ℤ) * x 21 + (94 : ℤ) * x 24 + (259 : ℤ) * x 25 + (631 : ℤ) * x 26 + (1065 : ℤ) * x 27 + (1499 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_097 x h
  have r2 := rank5_0201 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_139 x h
  have r6 := rank_147 x h
  have r7 := rank_158 x h
  have r8 := rank5_0949 x h
  linear_combination 5 * r0 + 11 * r1 + 42 * r2 + 8 * r3 + 79 * r4 + 5 * r5 + 5 * r6 + 20 * r7 + 42 * r8

theorem cut5_0817 (x : Coord) (h : Valid x) : (1986515 : ℤ) ≤ (-1499 : ℤ) * x 0 + (-1065 : ℤ) * x 1 + (-631 : ℤ) * x 2 + (-264 : ℤ) * x 3 + (85 : ℤ) * x 7 + (-185 : ℤ) * x 21 + (125 : ℤ) * x 24 + (239 : ℤ) * x 25 + (631 : ℤ) * x 26 + (1065 : ℤ) * x 27 + (1499 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0200 x h
  have r2 := rank5_0201 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_139 x h
  have r6 := rank_147 x h
  have r7 := rank_149 x h
  have r8 := rank5_0949 x h
  linear_combination 5 * r0 + 11 * r1 + 42 * r2 + 8 * r3 + 59 * r4 + 25 * r5 + 5 * r6 + 20 * r7 + 42 * r8

theorem cut5_0818 (x : Coord) (h : Valid x) : (594135 : ℤ) ≤ (-475 : ℤ) * x 0 + (-333 : ℤ) * x 1 + (-191 : ℤ) * x 2 + (-55 : ℤ) * x 3 + (66 : ℤ) * x 6 + (-38 : ℤ) * x 7 + (23 : ℤ) * x 21 + (55 : ℤ) * x 25 + (193 : ℤ) * x 26 + (319 : ℤ) * x 27 + (436 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0250 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank5_0685 x h
  have r7 := rank_175 x h
  have r8 := rank5_0993 x h
  linear_combination 5 * r0 + 14 * r1 + 20 * r2 + 5 * r3 + 2 * r4 + 12 * r5 + 4 * r6 + 5 * r7 + 4 * r8

theorem cut5_0819 (x : Coord) (h : Valid x) : (594401 : ℤ) ≤ (-475 : ℤ) * x 0 + (-333 : ℤ) * x 1 + (-191 : ℤ) * x 2 + (-55 : ℤ) * x 3 + (66 : ℤ) * x 6 + (-38 : ℤ) * x 7 + (21 : ℤ) * x 21 + (55 : ℤ) * x 25 + (193 : ℤ) * x 26 + (316 : ℤ) * x 27 + (441 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0299 x h
  have r4 := rank5_0458 x h
  have r5 := rank_148 x h
  have r6 := rank5_0685 x h
  have r7 := rank_175 x h
  have r8 := rank5_0993 x h
  linear_combination 5 * r0 + 19 * r1 + 15 * r2 + 5 * r3 + 2 * r4 + 12 * r5 + 4 * r6 + 5 * r7 + 4 * r8


end LeapsInBounds.Proofs.Golomb586Case5Direct
