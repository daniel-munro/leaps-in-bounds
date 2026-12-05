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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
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

theorem cut5_0900 (x : Coord) (h : Valid x) : (1347630 : ℤ) ≤ (-1000 : ℤ) * x 0 + (-694 : ℤ) * x 1 + (-388 : ℤ) * x 2 + (-133 : ℤ) * x 3 + (-118 : ℤ) * x 7 + (-63 : ℤ) * x 21 + (-27 : ℤ) * x 23 + (183 : ℤ) * x 25 + (444 : ℤ) * x 26 + (745 : ℤ) * x 27 + (1051 : ℤ) * x 28 := by
  have r0 := rank5_0122 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank5_0252 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_157 x h
  have r7 := rank_189 x h
  have r8 := rank5_0951 x h
  linear_combination 5 * r0 + 9 * r1 + 28 * r2 + 12 * r3 + 51 * r4 + 3 * r5 + 12 * r6 + 28 * r7 + 5 * r8

theorem cut5_0901 (x : Coord) (h : Valid x) : (194754 : ℤ) ≤ (-153 : ℤ) * x 0 + (-107 : ℤ) * x 1 + (-64 : ℤ) * x 2 + (-18 : ℤ) * x 3 + (16 : ℤ) * x 5 + (-10 : ℤ) * x 7 + (18 : ℤ) * x 25 + (64 : ℤ) * x 26 + (108 : ℤ) * x 27 + (146 : ℤ) * x 28 := by
  have r0 := rank5_0128 x h
  have r1 := rank5_0156 x h
  have r2 := rank_115 x h
  have r3 := rank_133 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank5_0862 x h
  linear_combination 5 * r0 + 2 * r1 + 4 * r2 + 3 * r3 + 2 * r4 + 3 * r5 + 4 * r6

theorem cut5_0902 (x : Coord) (h : Valid x) : (195543 : ℤ) ≤ (-156 : ℤ) * x 0 + (-110 : ℤ) * x 1 + (-64 : ℤ) * x 2 + (-18 : ℤ) * x 3 + (16 : ℤ) * x 5 + (-4 : ℤ) * x 7 + (18 : ℤ) * x 25 + (64 : ℤ) * x 26 + (108 : ℤ) * x 27 + (146 : ℤ) * x 28 := by
  have r0 := rank5_0128 x h
  have r1 := rank5_0156 x h
  have r2 := rank_115 x h
  have r3 := rank_136 x h
  have r4 := rank5_0601 x h
  have r5 := rank5_0623 x h
  have r6 := rank5_0862 x h
  linear_combination 5 * r0 + 2 * r1 + 4 * r2 + 3 * r3 + 2 * r4 + 3 * r5 + 4 * r6

theorem cut5_0903 (x : Coord) (h : Valid x) : (625589 : ℤ) ≤ (-470 : ℤ) * x 0 + (-328 : ℤ) * x 1 + (-206 : ℤ) * x 2 + (-66 : ℤ) * x 3 + (35 : ℤ) * x 5 + (-63 : ℤ) * x 7 + (43 : ℤ) * x 21 + (66 : ℤ) * x 25 + (206 : ℤ) * x 26 + (323 : ℤ) * x 27 + (460 : ℤ) * x 28 := by
  have r0 := rank5_0128 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_101 x h
  have r4 := rank_115 x h
  have r5 := rank5_0289 x h
  have r6 := rank_118 x h
  have r7 := rank5_0601 x h
  have r8 := rank5_0793 x h
  have r9 := rank_180 x h
  have r10 := rank5_1055 x h
  linear_combination 5 * r0 + 5 * r1 + 5 * r2 + 4 * r3 + 20 * r4 + 1 * r5 + 2 * r6 + 5 * r7 + 20 * r8 + 3 * r9 + 1 * r10

theorem cut5_0904 (x : Coord) (h : Valid x) : (372053 : ℤ) ≤ (-296 : ℤ) * x 0 + (-210 : ℤ) * x 1 + (-124 : ℤ) * x 2 + (-43 : ℤ) * x 3 + (13 : ℤ) * x 5 + (23 : ℤ) * x 7 + (9 : ℤ) * x 21 + (43 : ℤ) * x 25 + (124 : ℤ) * x 26 + (194 : ℤ) * x 27 + (267 : ℤ) * x 28 := by
  have r0 := rank5_0129 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_158 x h
  have r5 := rank5_0820 x h
  linear_combination 5 * r0 + 7 * r1 + 2 * r2 + 16 * r3 + 5 * r4 + 8 * r5

theorem cut5_0905 (x : Coord) (h : Valid x) : (445893 : ℤ) ≤ (-352 : ℤ) * x 0 + (-250 : ℤ) * x 1 + (-148 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (5 : ℤ) * x 5 + (21 : ℤ) * x 7 + (30 : ℤ) * x 21 + (46 : ℤ) * x 25 + (131 : ℤ) * x 26 + (233 : ℤ) * x 27 + (330 : ℤ) * x 28 := by
  have r0 := rank5_0129 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 9 * r1 + 4 * r2 + 17 * r3 + 5 * r4 + 11 * r5

theorem cut5_0906 (x : Coord) (h : Valid x) : (449826 : ℤ) ≤ (-352 : ℤ) * x 0 + (-250 : ℤ) * x 1 + (-148 : ℤ) * x 2 + (-55 : ℤ) * x 3 + (5 : ℤ) * x 5 + (21 : ℤ) * x 7 + (39 : ℤ) * x 21 + (46 : ℤ) * x 25 + (131 : ℤ) * x 26 + (233 : ℤ) * x 27 + (330 : ℤ) * x 28 := by
  have r0 := rank5_0129 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  have r6 := rank_176 x h
  linear_combination 5 * r0 + 9 * r1 + 4 * r2 + 17 * r3 + 5 * r4 + 2 * r5 + 9 * r6

theorem cut5_0907 (x : Coord) (h : Valid x) : (230292 : ℤ) ≤ (-175 : ℤ) * x 0 + (-125 : ℤ) * x 1 + (-76 : ℤ) * x 2 + (-30 : ℤ) * x 3 + (15 : ℤ) * x 7 + (-17 : ℤ) * x 21 + (15 : ℤ) * x 24 + (26 : ℤ) * x 25 + (75 : ℤ) * x 26 + (122 : ℤ) * x 27 + (170 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0202 x h
  have r2 := rank5_0246 x h
  have r3 := rank_139 x h
  have r4 := rank_147 x h
  have r5 := rank_165 x h
  have r6 := rank5_0827 x h
  have r7 := rank5_0950 x h
  linear_combination 5 * r0 + 1 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 3 * r5 + 1 * r6 + 1 * r7

theorem cut5_0908 (x : Coord) (h : Valid x) : (267980 : ℤ) ≤ (-199 : ℤ) * x 0 + (-141 : ℤ) * x 1 + (-89 : ℤ) * x 2 + (-31 : ℤ) * x 3 + (-24 : ℤ) * x 7 + (21 : ℤ) * x 12 + (19 : ℤ) * x 21 + (30 : ℤ) * x 25 + (79 : ℤ) * x 26 + (138 : ℤ) * x 27 + (197 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0194 x h
  have r2 := rank_115 x h
  have r3 := rank_120 x h
  have r4 := rank5_0580 x h
  have r5 := rank5_0754 x h
  have r6 := rank5_0755 x h
  have r7 := rank5_0831 x h
  have r8 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 9 * r2 + 2 * r3 + 1 * r4 + 1 * r5 + 8 * r6 + 1 * r7 + 1 * r8

theorem cut5_0909 (x : Coord) (h : Valid x) : (661509 : ℤ) ≤ (-485 : ℤ) * x 0 + (-341 : ℤ) * x 1 + (-216 : ℤ) * x 2 + (-81 : ℤ) * x 3 + (-39 : ℤ) * x 7 + (50 : ℤ) * x 21 + (25 : ℤ) * x 24 + (72 : ℤ) * x 25 + (197 : ℤ) * x 26 + (341 : ℤ) * x 27 + (477 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank5_0329 x h
  have r6 := rank_119 x h
  have r7 := rank5_0622 x h
  have r8 := rank_146 x h
  have r9 := rank5_0892 x h
  have r10 := rank5_0893 x h
  have r11 := rank5_1055 x h
  linear_combination 5 * r0 + 8 * r1 + 4 * r2 + 4 * r3 + 3 * r4 + 4 * r5 + 19 * r6 + 4 * r7 + 5 * r8 + 3 * r9 + 9 * r10 + 4 * r11

theorem cut5_0910 (x : Coord) (h : Valid x) : (663941 : ℤ) ≤ (-485 : ℤ) * x 0 + (-360 : ℤ) * x 1 + (-216 : ℤ) * x 2 + (-81 : ℤ) * x 3 + (-20 : ℤ) * x 7 + (50 : ℤ) * x 21 + (25 : ℤ) * x 24 + (72 : ℤ) * x 25 + (197 : ℤ) * x 26 + (341 : ℤ) * x 27 + (477 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank5_0329 x h
  have r6 := rank_120 x h
  have r7 := rank5_0622 x h
  have r8 := rank_146 x h
  have r9 := rank5_0892 x h
  have r10 := rank5_0893 x h
  have r11 := rank5_1055 x h
  linear_combination 5 * r0 + 8 * r1 + 4 * r2 + 4 * r3 + 3 * r4 + 4 * r5 + 19 * r6 + 4 * r7 + 5 * r8 + 3 * r9 + 9 * r10 + 4 * r11

theorem cut5_0911 (x : Coord) (h : Valid x) : (663192 : ℤ) ≤ (-485 : ℤ) * x 0 + (-360 : ℤ) * x 1 + (-216 : ℤ) * x 2 + (-81 : ℤ) * x 3 + (-20 : ℤ) * x 7 + (58 : ℤ) * x 21 + (17 : ℤ) * x 24 + (72 : ℤ) * x 25 + (197 : ℤ) * x 26 + (341 : ℤ) * x 27 + (477 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank5_0329 x h
  have r5 := rank_120 x h
  have r6 := rank5_0622 x h
  have r7 := rank_146 x h
  have r8 := rank_180 x h
  have r9 := rank_181 x h
  have r10 := rank5_0893 x h
  have r11 := rank5_1055 x h
  linear_combination 5 * r0 + 12 * r1 + 4 * r2 + 3 * r3 + 4 * r4 + 19 * r5 + 4 * r6 + 5 * r7 + 3 * r8 + 5 * r9 + 4 * r10 + 4 * r11

theorem cut5_0912 (x : Coord) (h : Valid x) : (1750135 : ℤ) ≤ (-1275 : ℤ) * x 0 + (-891 : ℤ) * x 1 + (-507 : ℤ) * x 2 + (-192 : ℤ) * x 3 + (-159 : ℤ) * x 7 + (-92 : ℤ) * x 8 + (176 : ℤ) * x 21 + (192 : ℤ) * x 25 + (532 : ℤ) * x 26 + (916 : ℤ) * x 27 + (1300 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0176 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank_118 x h
  have r6 := rank5_0648 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 5 * r0 + 26 * r1 + 17 * r2 + 15 * r3 + 17 * r4 + 44 * r5 + 25 * r6 + 26 * r7 + 17 * r8

theorem cut5_0913 (x : Coord) (h : Valid x) : (1755723 : ℤ) ≤ (-1275 : ℤ) * x 0 + (-891 : ℤ) * x 1 + (-551 : ℤ) * x 2 + (-192 : ℤ) * x 3 + (-115 : ℤ) * x 7 + (-92 : ℤ) * x 8 + (176 : ℤ) * x 21 + (192 : ℤ) * x 25 + (532 : ℤ) * x 26 + (916 : ℤ) * x 27 + (1300 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0176 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank_119 x h
  have r6 := rank5_0648 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 5 * r0 + 26 * r1 + 17 * r2 + 15 * r3 + 17 * r4 + 44 * r5 + 25 * r6 + 26 * r7 + 17 * r8

theorem cut5_0914 (x : Coord) (h : Valid x) : (1941056 : ℤ) ≤ (-1425 : ℤ) * x 0 + (-1001 : ℤ) * x 1 + (-577 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (-186 : ℤ) * x 7 + (150 : ℤ) * x 21 + (73 : ℤ) * x 24 + (212 : ℤ) * x 25 + (577 : ℤ) * x 26 + (1001 : ℤ) * x 27 + (1413 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0328 x h
  have r5 := rank_118 x h
  have r6 := rank5_0622 x h
  have r7 := rank_146 x h
  have r8 := rank5_0892 x h
  have r9 := rank5_0893 x h
  have r10 := rank5_1055 x h
  linear_combination 5 * r0 + 36 * r1 + 12 * r2 + 15 * r3 + 12 * r4 + 59 * r5 + 12 * r6 + 13 * r7 + 11 * r8 + 25 * r9 + 12 * r10

theorem cut5_0915 (x : Coord) (h : Valid x) : (1941596 : ℤ) ≤ (-1425 : ℤ) * x 0 + (-1001 : ℤ) * x 1 + (-577 : ℤ) * x 2 + (-212 : ℤ) * x 3 + (-61 : ℤ) * x 4 + (-150 : ℤ) * x 7 + (186 : ℤ) * x 21 + (237 : ℤ) * x 25 + (577 : ℤ) * x 26 + (1001 : ℤ) * x 27 + (1425 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_118 x h
  have r6 := rank_144 x h
  have r7 := rank5_0876 x h
  have r8 := rank_194 x h
  have r9 := rank5_1055 x h
  linear_combination 5 * r0 + 36 * r1 + 12 * r2 + 15 * r3 + 12 * r4 + 59 * r5 + 25 * r6 + 11 * r7 + 25 * r8 + 12 * r9

theorem cut5_0916 (x : Coord) (h : Valid x) : (1949089 : ℤ) ≤ (-1425 : ℤ) * x 0 + (-1001 : ℤ) * x 1 + (-636 : ℤ) * x 2 + (-212 : ℤ) * x 3 + (-61 : ℤ) * x 4 + (-91 : ℤ) * x 7 + (186 : ℤ) * x 21 + (237 : ℤ) * x 25 + (577 : ℤ) * x 26 + (1001 : ℤ) * x 27 + (1425 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_119 x h
  have r6 := rank_144 x h
  have r7 := rank5_0876 x h
  have r8 := rank_194 x h
  have r9 := rank5_1055 x h
  linear_combination 5 * r0 + 36 * r1 + 12 * r2 + 15 * r3 + 12 * r4 + 59 * r5 + 25 * r6 + 11 * r7 + 25 * r8 + 12 * r9

theorem cut5_0917 (x : Coord) (h : Valid x) : (1771443 : ℤ) ≤ (-1300 : ℤ) * x 0 + (-960 : ℤ) * x 1 + (-576 : ℤ) * x 2 + (-192 : ℤ) * x 3 + (-71 : ℤ) * x 7 + (-17 : ℤ) * x 12 + (176 : ℤ) * x 21 + (192 : ℤ) * x 25 + (532 : ℤ) * x 26 + (916 : ℤ) * x 27 + (1300 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0285 x h
  have r4 := rank_120 x h
  have r5 := rank_142 x h
  have r6 := rank_180 x h
  have r7 := rank5_1055 x h
  linear_combination 5 * r0 + 43 * r1 + 15 * r2 + 17 * r3 + 44 * r4 + 25 * r5 + 26 * r6 + 17 * r7

theorem cut5_0918 (x : Coord) (h : Valid x) : (1754368 : ℤ) ≤ (-1300 : ℤ) * x 0 + (-916 : ℤ) * x 1 + (-532 : ℤ) * x 2 + (-192 : ℤ) * x 3 + (-176 : ℤ) * x 7 + (50 : ℤ) * x 20 + (176 : ℤ) * x 21 + (192 : ℤ) * x 25 + (532 : ℤ) * x 26 + (891 : ℤ) * x 27 + (1275 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0289 x h
  have r4 := rank_118 x h
  have r5 := rank5_0593 x h
  have r6 := rank_180 x h
  have r7 := rank5_1055 x h
  linear_combination 5 * r0 + 43 * r1 + 15 * r2 + 17 * r3 + 44 * r4 + 25 * r5 + 26 * r6 + 17 * r7

theorem cut5_0919 (x : Coord) (h : Valid x) : (1759956 : ℤ) ≤ (-1300 : ℤ) * x 0 + (-916 : ℤ) * x 1 + (-576 : ℤ) * x 2 + (-192 : ℤ) * x 3 + (-132 : ℤ) * x 7 + (50 : ℤ) * x 20 + (176 : ℤ) * x 21 + (192 : ℤ) * x 25 + (532 : ℤ) * x 26 + (891 : ℤ) * x 27 + (1275 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0289 x h
  have r4 := rank_119 x h
  have r5 := rank5_0593 x h
  have r6 := rank_180 x h
  have r7 := rank5_1055 x h
  linear_combination 5 * r0 + 43 * r1 + 15 * r2 + 17 * r3 + 44 * r4 + 25 * r5 + 26 * r6 + 17 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
