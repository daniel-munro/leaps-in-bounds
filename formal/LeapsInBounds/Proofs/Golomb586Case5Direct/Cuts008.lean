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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank047
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank085
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank113
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank124
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0160 (x : Coord) (h : Valid x) : (441178 : ℤ) ≤ (-333 : ℤ) * x 0 + (-231 : ℤ) * x 1 + (-129 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-43 : ℤ) * x 7 + (12 : ℤ) * x 11 + (11 : ℤ) * x 21 + (47 : ℤ) * x 25 + (146 : ℤ) * x 26 + (231 : ℤ) * x 27 + (333 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank5_0951 x h
  linear_combination 1 * r0 + 1 * r1 + 12 * r2 + 4 * r3 + 17 * r4 + 5 * r5 + 9 * r6 + 2 * r7

theorem cut5_0161 (x : Coord) (h : Valid x) : (788774 : ℤ) ≤ (-584 : ℤ) * x 0 + (-406 : ℤ) * x 1 + (-243 : ℤ) * x 2 + (-85 : ℤ) * x 3 + (16 : ℤ) * x 5 + (-82 : ℤ) * x 7 + (34 : ℤ) * x 21 + (97 : ℤ) * x 25 + (263 : ℤ) * x 26 + (406 : ℤ) * x 27 + (584 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_115 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank5_0793 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  linear_combination 1 * r0 + 10 * r1 + 11 * r2 + 1 * r3 + 15 * r4 + 20 * r5 + 4 * r6 + 15 * r7 + 11 * r8 + 1 * r9

theorem cut5_0162 (x : Coord) (h : Valid x) : (1217797 : ℤ) ≤ (-903 : ℤ) * x 0 + (-629 : ℤ) * x 1 + (-393 : ℤ) * x 2 + (-130 : ℤ) * x 3 + (56 : ℤ) * x 5 + (-142 : ℤ) * x 7 + (73 : ℤ) * x 21 + (137 : ℤ) * x 25 + (403 : ℤ) * x 26 + (627 : ℤ) * x 27 + (901 : ℤ) * x 28 := by
  have r0 := rank5_0074 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_115 x h
  have r5 := rank5_0363 x h
  have r6 := rank5_0383 x h
  have r7 := rank5_0429 x h
  have r8 := rank_123 x h
  have r9 := rank5_0595 x h
  have r10 := rank_150 x h
  have r11 := rank5_0792 x h
  have r12 := rank5_0793 x h
  have r13 := rank5_0801 x h
  have r14 := rank_180 x h
  have r15 := rank5_0956 x h
  have r16 := rank5_1054 x h
  linear_combination 1 * r0 + 8 * r1 + 14 * r2 + 12 * r3 + 37 * r4 + 2 * r5 + 2 * r6 + 1 * r7 + 7 * r8 + 2 * r9 + 2 * r10 + 2 * r11 + 33 * r12 + 5 * r13 + 3 * r14 + 4 * r15 + 2 * r16

theorem cut5_0163 (x : Coord) (h : Valid x) : (1039795 : ℤ) ≤ (-835 : ℤ) * x 0 + (-583 : ℤ) * x 1 + (-332 : ℤ) * x 2 + (-125 : ℤ) * x 3 + (97 : ℤ) * x 5 + (9 : ℤ) * x 7 + (-48 : ℤ) * x 21 + (110 : ℤ) * x 25 + (331 : ℤ) * x 26 + (583 : ℤ) * x 27 + (793 : ℤ) * x 28 := by
  have r0 := rank5_0075 x h
  have r1 := rank5_0128 x h
  have r2 := rank_115 x h
  have r3 := rank_136 x h
  have r4 := rank_140 x h
  have r5 := rank5_0514 x h
  have r6 := rank5_0518 x h
  have r7 := rank_158 x h
  have r8 := rank5_0711 x h
  have r9 := rank5_0862 x h
  have r10 := rank5_0866 x h
  linear_combination 1 * r0 + 42 * r1 + 9 * r2 + 18 * r3 + 2 * r4 + 13 * r5 + 1 * r6 + 17 * r7 + 14 * r8 + 8 * r9 + 1 * r10

theorem cut5_0164 (x : Coord) (h : Valid x) : (688926 : ℤ) ≤ (-512 : ℤ) * x 0 + (-356 : ℤ) * x 1 + (-226 : ℤ) * x 2 + (-70 : ℤ) * x 3 + (-38 : ℤ) * x 7 + (22 : ℤ) * x 11 + (-35 : ℤ) * x 21 + (70 : ℤ) * x 25 + (226 : ℤ) * x 26 + (382 : ℤ) * x 27 + (537 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0077 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank5_0621 x h
  have r6 := rank_148 x h
  have r7 := rank_173 x h
  have r8 := rank5_0868 x h
  linear_combination 1 * r0 + 1 * r1 + 19 * r2 + 6 * r3 + 26 * r4 + 1 * r5 + 7 * r6 + 16 * r7 + 1 * r8

theorem cut5_0165 (x : Coord) (h : Valid x) : (372300 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-45 : ℤ) * x 3 + (9 : ℤ) * x 7 + (9 : ℤ) * x 17 + (-19 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  have r7 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 1 * r6 + 8 * r7

theorem cut5_0166 (x : Coord) (h : Valid x) : (367695 : ℤ) ≤ (-269 : ℤ) * x 0 + (-187 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (-23 : ℤ) * x 7 + (-19 : ℤ) * x 21 + (23 : ℤ) * x 22 + (38 : ℤ) * x 25 + (119 : ℤ) * x 26 + (198 : ℤ) * x 27 + (280 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0182 x h
  have r2 := rank_104 x h
  have r3 := rank5_0239 x h
  have r4 := rank_133 x h
  have r5 := rank_144 x h
  have r6 := rank5_0685 x h
  have r7 := rank_177 x h
  have r8 := rank_180 x h
  have r9 := rank_181 x h
  have r10 := rank5_0904 x h
  have r11 := rank5_0992 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 2 * r5 + 2 * r6 + 4 * r7 + 1 * r8 + 2 * r9 + 1 * r10 + 1 * r11

theorem cut5_0167 (x : Coord) (h : Valid x) : (462586 : ℤ) ≤ (-360 : ℤ) * x 0 + (-256 : ℤ) * x 1 + (-152 : ℤ) * x 2 + (-48 : ℤ) * x 3 + (-8 : ℤ) * x 7 + (47 : ℤ) * x 12 + (-14 : ℤ) * x 21 + (48 : ℤ) * x 25 + (152 : ℤ) * x 26 + (251 : ℤ) * x 27 + (340 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_097 x h
  have r2 := rank5_0183 x h
  have r3 := rank5_0205 x h
  have r4 := rank5_0248 x h
  have r5 := rank_115 x h
  have r6 := rank5_0485 x h
  have r7 := rank5_0606 x h
  have r8 := rank5_0631 x h
  have r9 := rank5_0789 x h
  have r10 := rank5_0856 x h
  linear_combination 1 * r0 + 4 * r1 + 1 * r2 + 4 * r3 + 10 * r4 + 2 * r5 + 11 * r6 + 5 * r7 + 4 * r8 + 5 * r9 + 5 * r10

theorem cut5_0168 (x : Coord) (h : Valid x) : (97275 : ℤ) ≤ (-75 : ℤ) * x 0 + (-53 : ℤ) * x 1 + (-31 : ℤ) * x 2 + (-12 : ℤ) * x 3 + (4 : ℤ) * x 7 + (8 : ℤ) * x 20 + (-9 : ℤ) * x 21 + (11 : ℤ) * x 25 + (31 : ℤ) * x 26 + (52 : ℤ) * x 27 + (74 : ℤ) * x 28 := by
  have r0 := rank5_0082 x h
  have r1 := rank5_0138 x h
  have r2 := rank5_0139 x h
  have r3 := rank_136 x h
  have r4 := rank5_0514 x h
  have r5 := rank5_0603 x h
  have r6 := rank_173 x h
  have r7 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 4 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7

theorem cut5_0169 (x : Coord) (h : Valid x) : (96997 : ℤ) ≤ (-75 : ℤ) * x 0 + (-53 : ℤ) * x 1 + (-31 : ℤ) * x 2 + (-12 : ℤ) * x 3 + (5 : ℤ) * x 7 + (7 : ℤ) * x 20 + (-9 : ℤ) * x 21 + (10 : ℤ) * x 25 + (31 : ℤ) * x 26 + (53 : ℤ) * x 27 + (74 : ℤ) * x 28 := by
  have r0 := rank5_0082 x h
  have r1 := rank5_0138 x h
  have r2 := rank_136 x h
  have r3 := rank5_0514 x h
  have r4 := rank5_0626 x h
  have r5 := rank_173 x h
  have r6 := rank_175 x h
  linear_combination 1 * r0 + 2 * r1 + 4 * r2 + 1 * r3 + 1 * r4 + 1 * r5 + 1 * r6

theorem cut5_0170 (x : Coord) (h : Valid x) : (363315 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-38 : ℤ) * x 3 + (-9 : ℤ) * x 6 + (19 : ℤ) * x 7 + (33 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0173 x h
  have r4 := rank_113 x h
  have r5 := rank5_0269 x h
  have r6 := rank_121 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  have r9 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 8 * r3 + 2 * r4 + 1 * r5 + 14 * r6 + 4 * r7 + 8 * r8 + 1 * r9

theorem cut5_0171 (x : Coord) (h : Valid x) : (364027 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (18 : ℤ) * x 7 + (33 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_176 x h
  have r8 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 8 * r2 + 1 * r3 + 3 * r4 + 14 * r5 + 4 * r6 + 8 * r7 + 1 * r8

theorem cut5_0172 (x : Coord) (h : Valid x) : (366798 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 11 + (33 : ℤ) * x 21 + (45 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_181 x h
  have r7 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 1 * r6 + 8 * r7

theorem cut5_0173 (x : Coord) (h : Valid x) : (363764 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-1 : ℤ) * x 18 + (33 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_176 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0174 (x : Coord) (h : Valid x) : (365366 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-10 : ℤ) * x 18 + (33 : ℤ) * x 21 + (46 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_188 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0175 (x : Coord) (h : Valid x) : (368618 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 11 + (19 : ℤ) * x 21 + (45 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_148 x h
  have r6 := rank_181 x h
  have r7 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 1 * r6 + 8 * r7

theorem cut5_0176 (x : Coord) (h : Valid x) : (365964 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-12 : ℤ) * x 16 + (36 : ℤ) * x 21 + (45 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0397 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_181 x h
  have r8 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 9 * r4 + 5 * r5 + 4 * r6 + 1 * r7 + 8 * r8

theorem cut5_0177 (x : Coord) (h : Valid x) : (366432 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-16 : ℤ) * x 16 + (22 : ℤ) * x 21 + (45 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0435 x h
  have r5 := rank_127 x h
  have r6 := rank5_0662 x h
  have r7 := rank_180 x h
  have r8 := rank_191 x h
  have r9 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 9 * r4 + 5 * r5 + 4 * r6 + 1 * r7 + 3 * r8 + 5 * r9

theorem cut5_0178 (x : Coord) (h : Valid x) : (363222 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (-10 : ℤ) * x 6 + (19 : ℤ) * x 7 + (33 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0173 x h
  have r3 := rank_113 x h
  have r4 := rank5_0269 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  have r8 := rank_180 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 2 * r3 + 1 * r4 + 14 * r5 + 4 * r6 + 8 * r7 + 1 * r8

theorem cut5_0179 (x : Coord) (h : Valid x) : (365875 : ℤ) ≤ (-280 : ℤ) * x 0 + (-198 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-38 : ℤ) * x 3 + (-23 : ℤ) * x 6 + (19 : ℤ) * x 7 + (37 : ℤ) * x 21 + (41 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0173 x h
  have r3 := rank5_0268 x h
  have r4 := rank_121 x h
  have r5 := rank_146 x h
  have r6 := rank5_0678 x h
  have r7 := rank_175 x h
  have r8 := rank_180 x h
  have r9 := rank_191 x h
  have r10 := rank5_0941 x h
  have r11 := rank5_0942 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 2 * r5 + 2 * r6 + 4 * r7 + 1 * r8 + 2 * r9 + 1 * r10 + 1 * r11


end LeapsInBounds.Proofs.Golomb586Case5Direct
