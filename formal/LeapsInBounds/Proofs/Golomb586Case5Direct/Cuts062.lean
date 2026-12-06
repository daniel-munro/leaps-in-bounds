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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank090
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank101
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank113
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank116
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank121
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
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

theorem cut5_1240 (x : Coord) (h : Valid x) : (5850252 : ℤ) ≤ (-4380 : ℤ) * x 0 + (-3046 : ℤ) * x 1 + (-1712 : ℤ) * x 2 + (-607 : ℤ) * x 3 + (-553 : ℤ) * x 7 + (173 : ℤ) * x 11 + (-83 : ℤ) * x 21 + (612 : ℤ) * x 25 + (1941 : ℤ) * x 26 + (3275 : ℤ) * x 27 + (4380 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0458 x h
  have r4 := rank_141 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank_173 x h
  have r8 := rank5_0913 x h
  linear_combination 15 * r0 + 163 * r1 + 48 * r2 + 229 * r3 + 5 * r4 + 5 * r5 + 55 * r6 + 142 * r7 + 5 * r8

theorem cut5_1241 (x : Coord) (h : Valid x) : (5879793 : ℤ) ≤ (-4380 : ℤ) * x 0 + (-3046 : ℤ) * x 1 + (-1712 : ℤ) * x 2 + (-607 : ℤ) * x 3 + (-553 : ℤ) * x 7 + (173 : ℤ) * x 11 + (-312 : ℤ) * x 21 + (612 : ℤ) * x 25 + (1941 : ℤ) * x 26 + (3275 : ℤ) * x 27 + (4609 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_141 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank_173 x h
  have r8 := rank5_0913 x h
  linear_combination 15 * r0 + 163 * r1 + 48 * r2 + 229 * r3 + 5 * r4 + 5 * r5 + 55 * r6 + 142 * r7 + 5 * r8

theorem cut5_1242 (x : Coord) (h : Valid x) : (5909563 : ℤ) ≤ (-4380 : ℤ) * x 0 + (-3046 : ℤ) * x 1 + (-1941 : ℤ) * x 2 + (-607 : ℤ) * x 3 + (-324 : ℤ) * x 7 + (173 : ℤ) * x 11 + (-312 : ℤ) * x 21 + (612 : ℤ) * x 25 + (1941 : ℤ) * x 26 + (3275 : ℤ) * x 27 + (4609 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_141 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank_173 x h
  have r8 := rank5_0913 x h
  linear_combination 15 * r0 + 163 * r1 + 48 * r2 + 229 * r3 + 5 * r4 + 5 * r5 + 55 * r6 + 142 * r7 + 5 * r8

theorem cut5_1243 (x : Coord) (h : Valid x) : (5588085 : ℤ) ≤ (-4210 : ℤ) * x 0 + (-2932 : ℤ) * x 1 + (-1654 : ℤ) * x 2 + (-579 : ℤ) * x 3 + (-536 : ℤ) * x 7 + (201 : ℤ) * x 11 + (147 : ℤ) * x 21 + (584 : ℤ) * x 25 + (1857 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4190 : ℤ) * x 28 := by
  have r0 := rank5_0077 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_115 x h
  have r4 := rank5_0431 x h
  have r5 := rank_123 x h
  have r6 := rank5_0613 x h
  have r7 := rank5_0660 x h
  have r8 := rank_148 x h
  have r9 := rank_167 x h
  have r10 := rank_173 x h
  have r11 := rank_175 x h
  have r12 := rank5_0868 x h
  have r13 := rank5_0960 x h
  have r14 := rank5_1051 x h
  linear_combination 15 * r0 + 156 * r1 + 51 * r2 + 5 * r3 + 5 * r4 + 198 * r5 + 15 * r6 + 5 * r7 + 50 * r8 + 5 * r9 + 109 * r10 + 10 * r11 + 5 * r12 + 5 * r13 + 5 * r14

theorem cut5_1244 (x : Coord) (h : Valid x) : (5879793 : ℤ) ≤ (-4609 : ℤ) * x 0 + (-3275 : ℤ) * x 1 + (-1941 : ℤ) * x 2 + (-612 : ℤ) * x 3 + (312 : ℤ) * x 7 + (-173 : ℤ) * x 17 + (553 : ℤ) * x 21 + (607 : ℤ) * x 25 + (1712 : ℤ) * x 26 + (3046 : ℤ) * x 27 + (4380 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_141 x h
  have r5 := rank_144 x h
  have r6 := rank_148 x h
  have r7 := rank_173 x h
  have r8 := rank_184 x h
  linear_combination 15 * r0 + 163 * r1 + 48 * r2 + 229 * r3 + 5 * r4 + 5 * r5 + 55 * r6 + 142 * r7 + 5 * r8

theorem cut5_1245 (x : Coord) (h : Valid x) : (1682230 : ℤ) ≤ (-1240 : ℤ) * x 0 + (-854 : ℤ) * x 1 + (-546 : ℤ) * x 2 + (-163 : ℤ) * x 3 + (-26 : ℤ) * x 7 + (-101 : ℤ) * x 12 + (-89 : ℤ) * x 21 + (214 : ℤ) * x 25 + (549 : ℤ) * x 26 + (935 : ℤ) * x 27 + (1321 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank5_0155 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank5_0636 x h
  have r5 := rank_157 x h
  have r6 := rank5_0708 x h
  have r7 := rank5_0861 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0909 x h
  have r10 := rank5_0920 x h
  have r11 := rank5_0971 x h
  linear_combination 15 * r0 + 37 * r1 + 13 * r2 + 65 * r3 + 3 * r4 + 11 * r5 + 10 * r6 + 13 * r7 + 11 * r8 + 3 * r9 + 3 * r10 + 9 * r11

theorem cut5_1246 (x : Coord) (h : Valid x) : (1699325 : ℤ) ≤ (-1305 : ℤ) * x 0 + (-919 : ℤ) * x 1 + (-546 : ℤ) * x 2 + (-163 : ℤ) * x 3 + (104 : ℤ) * x 7 + (-101 : ℤ) * x 12 + (-89 : ℤ) * x 21 + (214 : ℤ) * x 25 + (549 : ℤ) * x 26 + (935 : ℤ) * x 27 + (1321 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank5_0155 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0636 x h
  have r5 := rank_157 x h
  have r6 := rank5_0708 x h
  have r7 := rank5_0861 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0909 x h
  have r10 := rank5_0920 x h
  have r11 := rank5_0971 x h
  linear_combination 15 * r0 + 37 * r1 + 13 * r2 + 65 * r3 + 3 * r4 + 11 * r5 + 10 * r6 + 13 * r7 + 11 * r8 + 3 * r9 + 3 * r10 + 9 * r11

theorem cut5_1247 (x : Coord) (h : Valid x) : (3953183 : ℤ) ≤ (-2897 : ℤ) * x 0 + (-2025 : ℤ) * x 1 + (-1153 : ℤ) * x 2 + (-393 : ℤ) * x 3 + (-161 : ℤ) * x 7 + (-390 : ℤ) * x 8 + (286 : ℤ) * x 21 + (451 : ℤ) * x 25 + (1278 : ℤ) * x 26 + (2107 : ℤ) * x 27 + (2897 : ℤ) * x 28 := by
  have r0 := rank5_0097 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank5_0194 x h
  have r5 := rank_113 x h
  have r6 := rank5_0285 x h
  have r7 := rank5_0292 x h
  have r8 := rank5_0590 x h
  have r9 := rank5_0617 x h
  have r10 := rank_180 x h
  have r11 := rank5_0984 x h
  have r12 := rank5_1055 x h
  linear_combination 15 * r0 + 30 * r1 + 9 * r2 + 15 * r3 + 35 * r4 + 62 * r5 + 35 * r6 + 30 * r7 + 43 * r8 + 82 * r9 + 15 * r10 + 30 * r11 + 35 * r12

theorem cut5_1248 (x : Coord) (h : Valid x) : (364948 : ℤ) ≤ (-300 : ℤ) * x 0 + (-210 : ℤ) * x 1 + (-120 : ℤ) * x 2 + (-30 : ℤ) * x 3 + (36 : ℤ) * x 5 + (-2 : ℤ) * x 7 + (4 : ℤ) * x 21 + (30 : ℤ) * x 25 + (120 : ℤ) * x 26 + (205 : ℤ) * x 27 + (267 : ℤ) * x 28 := by
  have r0 := rank5_0128 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_140 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank5_0820 x h
  linear_combination 15 * r0 + 8 * r1 + 1 * r2 + 4 * r3 + 4 * r4 + 7 * r5 + 6 * r6

theorem cut5_1249 (x : Coord) (h : Valid x) : (1353505 : ℤ) ≤ (-1027 : ℤ) * x 0 + (-703 : ℤ) * x 1 + (-438 : ℤ) * x 2 + (-116 : ℤ) * x 3 + (-66 : ℤ) * x 7 + (86 : ℤ) * x 21 + (-142 : ℤ) * x 23 + (136 : ℤ) * x 25 + (440 : ℤ) * x 26 + (762 : ℤ) * x 27 + (1068 : ℤ) * x 28 := by
  have r0 := rank5_0137 x h
  have r1 := rank5_0138 x h
  have r2 := rank5_0252 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0287 x h
  have r5 := rank5_0666 x h
  have r6 := rank_157 x h
  have r7 := rank5_0776 x h
  have r8 := rank5_0814 x h
  have r9 := rank5_0951 x h
  linear_combination 15 * r0 + 37 * r1 + 24 * r2 + 4 * r3 + 16 * r4 + 26 * r5 + 4 * r6 + 2 * r7 + 18 * r8 + 16 * r9

theorem cut5_1250 (x : Coord) (h : Valid x) : (772623 : ℤ) ≤ (-566 : ℤ) * x 0 + (-396 : ℤ) * x 1 + (-235 : ℤ) * x 2 + (-65 : ℤ) * x 3 + (-29 : ℤ) * x 7 + (-68 : ℤ) * x 8 + (11 : ℤ) * x 21 + (97 : ℤ) * x 25 + (255 : ℤ) * x 26 + (413 : ℤ) * x 27 + (583 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0194 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank5_0581 x h
  have r5 := rank5_0647 x h
  have r6 := rank_191 x h
  have r7 := rank5_0928 x h
  have r8 := rank5_1055 x h
  linear_combination 15 * r0 + 5 * r1 + 19 * r2 + 9 * r3 + 12 * r4 + 8 * r5 + 5 * r6 + 7 * r7 + 5 * r8

theorem cut5_1251 (x : Coord) (h : Valid x) : (2034370 : ℤ) ≤ (-1519 : ℤ) * x 0 + (-1067 : ℤ) * x 1 + (-627 : ℤ) * x 2 + (-226 : ℤ) * x 3 + (-179 : ℤ) * x 7 + (168 : ℤ) * x 21 + (181 : ℤ) * x 22 + (226 : ℤ) * x 25 + (627 : ℤ) * x 26 + (982 : ℤ) * x 27 + (1434 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_106 x h
  have r3 := rank5_0198 x h
  have r4 := rank5_0238 x h
  have r5 := rank5_0592 x h
  have r6 := rank5_0759 x h
  have r7 := rank5_0803 x h
  have r8 := rank_180 x h
  have r9 := rank5_1029 x h
  linear_combination 15 * r0 + 11 * r1 + 23 * r2 + 6 * r3 + 79 * r4 + 1 * r5 + 51 * r6 + 11 * r7 + 23 * r8 + 6 * r9

theorem cut5_1252 (x : Coord) (h : Valid x) : (936954 : ℤ) ≤ (-763 : ℤ) * x 0 + (-521 : ℤ) * x 1 + (-279 : ℤ) * x 2 + (-54 : ℤ) * x 3 + (-99 : ℤ) * x 7 + (93 : ℤ) * x 10 + (77 : ℤ) * x 21 + (74 : ℤ) * x 25 + (279 : ℤ) * x 26 + (489 : ℤ) * x 27 + (704 : ℤ) * x 28 := by
  have r0 := rank5_0002 x h
  have r1 := rank_093 x h
  have r2 := rank_099 x h
  have r3 := rank_102 x h
  have r4 := rank5_0246 x h
  have r5 := rank_113 x h
  have r6 := rank_115 x h
  have r7 := rank5_0289 x h
  have r8 := rank5_0394 x h
  have r9 := rank_148 x h
  have r10 := rank5_0805 x h
  have r11 := rank5_0830 x h
  have r12 := rank5_1024 x h
  have r13 := rank5_1029 x h
  linear_combination 16 * r0 + 5 * r1 + 7 * r2 + 12 * r3 + 19 * r4 + 6 * r5 + 5 * r6 + 7 * r7 + 5 * r8 + 15 * r9 + 4 * r10 + 8 * r11 + 5 * r12 + 7 * r13

theorem cut5_1253 (x : Coord) (h : Valid x) : (3212113 : ℤ) ≤ (-2371 : ℤ) * x 0 + (-1659 : ℤ) * x 1 + (-955 : ℤ) * x 2 + (-356 : ℤ) * x 3 + (-366 : ℤ) * x 7 + (101 : ℤ) * x 16 + (201 : ℤ) * x 21 + (379 : ℤ) * x 25 + (996 : ℤ) * x 26 + (1659 : ℤ) * x 27 + (2371 : ℤ) * x 28 := by
  have r0 := rank5_0025 x h
  have r1 := rank_093 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_115 x h
  have r6 := rank_123 x h
  have r7 := rank5_0748 x h
  have r8 := rank5_0777 x h
  have r9 := rank_177 x h
  have r10 := rank_191 x h
  have r11 := rank5_1055 x h
  linear_combination 16 * r0 + 8 * r1 + 31 * r2 + 28 * r3 + 16 * r4 + 77 * r5 + 41 * r6 + 72 * r7 + 8 * r8 + 31 * r9 + 23 * r10 + 5 * r11

theorem cut5_1254 (x : Coord) (h : Valid x) : (2125848 : ℤ) ≤ (-1680 : ℤ) * x 0 + (-1198 : ℤ) * x 1 + (-716 : ℤ) * x 2 + (-250 : ℤ) * x 3 + (135 : ℤ) * x 7 + (98 : ℤ) * x 16 + (138 : ℤ) * x 21 + (234 : ℤ) * x 25 + (625 : ℤ) * x 26 + (1066 : ℤ) * x 27 + (1548 : ℤ) * x 28 := by
  have r0 := rank5_0025 x h
  have r1 := rank5_0143 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank5_0767 x h
  have r8 := rank_174 x h
  linear_combination 16 * r0 + 41 * r1 + 1 * r2 + 12 * r3 + 91 * r4 + 16 * r5 + 7 * r6 + 41 * r7 + 16 * r8

theorem cut5_1255 (x : Coord) (h : Valid x) : (5740839 : ℤ) ≤ (-4324 : ℤ) * x 0 + (-3022 : ℤ) * x 1 + (-1720 : ℤ) * x 2 + (-723 : ℤ) * x 3 + (-649 : ℤ) * x 7 + (554 : ℤ) * x 13 + (399 : ℤ) * x 21 + (634 : ℤ) * x 25 + (1720 : ℤ) * x 26 + (2932 : ℤ) * x 27 + (4199 : ℤ) * x 28 := by
  have r0 := rank5_0033 x h
  have r1 := rank5_0043 x h
  have r2 := rank_094 x h
  have r3 := rank_098 x h
  have r4 := rank5_0178 x h
  have r5 := rank5_0235 x h
  have r6 := rank5_0271 x h
  have r7 := rank5_0389 x h
  have r8 := rank5_0593 x h
  have r9 := rank5_0668 x h
  have r10 := rank5_0714 x h
  have r11 := rank5_0721 x h
  have r12 := rank_169 x h
  have r13 := rank_181 x h
  linear_combination 16 * r0 + 7 * r1 + 1 * r2 + 89 * r3 + 35 * r4 + 54 * r5 + 56 * r6 + 160 * r7 + 36 * r8 + 17 * r9 + 40 * r10 + 16 * r11 + 35 * r12 + 89 * r13

theorem cut5_1256 (x : Coord) (h : Valid x) : (1939912 : ℤ) ≤ (-1455 : ℤ) * x 0 + (-1007 : ℤ) * x 1 + (-615 : ℤ) * x 2 + (-174 : ℤ) * x 3 + (-65 : ℤ) * x 7 + (-134 : ℤ) * x 13 + (131 : ℤ) * x 21 + (222 : ℤ) * x 25 + (621 : ℤ) * x 26 + (1014 : ℤ) * x 27 + (1462 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0049 x h
  have r2 := rank5_0153 x h
  have r3 := rank5_0170 x h
  have r4 := rank5_0227 x h
  have r5 := rank_113 x h
  have r6 := rank5_0285 x h
  have r7 := rank_124 x h
  have r8 := rank5_0648 x h
  have r9 := rank5_0665 x h
  have r10 := rank5_0675 x h
  have r11 := rank5_0728 x h
  have r12 := rank5_0736 x h
  have r13 := rank5_0742 x h
  have r14 := rank5_0936 x h
  have r15 := rank5_0938 x h
  have r16 := rank5_0978 x h
  have r17 := rank5_1054 x h
  linear_combination 16 * r0 + 1 * r1 + 25 * r2 + 20 * r3 + 2 * r4 + 27 * r5 + 1 * r6 + 55 * r7 + 6 * r8 + 1 * r9 + 22 * r10 + 2 * r11 + 1 * r12 + 1 * r13 + 18 * r14 + 1 * r15 + 24 * r16 + 1 * r17

theorem cut5_1257 (x : Coord) (h : Valid x) : (1813935 : ℤ) ≤ (-1369 : ℤ) * x 0 + (-945 : ℤ) * x 1 + (-521 : ℤ) * x 2 + (-164 : ℤ) * x 3 + (-127 : ℤ) * x 7 + (-104 : ℤ) * x 13 + (120 : ℤ) * x 21 + (208 : ℤ) * x 25 + (588 : ℤ) * x 26 + (945 : ℤ) * x 27 + (1369 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank5_0170 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank5_0936 x h
  have r8 := rank5_0978 x h
  linear_combination 16 * r0 + 28 * r1 + 16 * r2 + 1 * r3 + 19 * r4 + 67 * r5 + 21 * r6 + 17 * r7 + 27 * r8

theorem cut5_1258 (x : Coord) (h : Valid x) : (1839718 : ℤ) ≤ (-1436 : ℤ) * x 0 + (-1012 : ℤ) * x 1 + (-588 : ℤ) * x 2 + (-164 : ℤ) * x 3 + (75 : ℤ) * x 7 + (-105 : ℤ) * x 13 + (120 : ℤ) * x 21 + (208 : ℤ) * x 25 + (588 : ℤ) * x 26 + (945 : ℤ) * x 27 + (1369 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank5_0170 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank5_0936 x h
  have r8 := rank5_0938 x h
  have r9 := rank5_0978 x h
  linear_combination 16 * r0 + 28 * r1 + 17 * r2 + 19 * r3 + 67 * r4 + 1 * r5 + 20 * r6 + 16 * r7 + 1 * r8 + 27 * r9

theorem cut5_1259 (x : Coord) (h : Valid x) : (3543063 : ℤ) ≤ (-2654 : ℤ) * x 0 + (-1957 : ℤ) * x 1 + (-1155 : ℤ) * x 2 + (-370 : ℤ) * x 3 + (-132 : ℤ) * x 7 + (88 : ℤ) * x 11 + (339 : ℤ) * x 21 + (353 : ℤ) * x 25 + (1050 : ℤ) * x 26 + (1835 : ℤ) * x 27 + (2603 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank5_0290 x h
  have r6 := rank_120 x h
  have r7 := rank_148 x h
  have r8 := rank_168 x h
  have r9 := rank_175 x h
  have r10 := rank_181 x h
  have r11 := rank5_1028 x h
  linear_combination 16 * r0 + 3 * r1 + 85 * r2 + 17 * r3 + 25 * r4 + 17 * r5 + 105 * r6 + 48 * r7 + 17 * r8 + 34 * r9 + 17 * r10 + 17 * r11


end LeapsInBounds.Proofs.Golomb586Case5Direct
