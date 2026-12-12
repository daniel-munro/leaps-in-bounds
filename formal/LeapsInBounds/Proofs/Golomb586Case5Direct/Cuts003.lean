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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0060 (x : Coord) (h : Valid x) : (148421 : ℤ) ≤ (-115 : ℤ) * x 0 + (-81 : ℤ) * x 1 + (-47 : ℤ) * x 2 + (-15 : ℤ) * x 3 + (9 : ℤ) * x 7 + (-7 : ℤ) * x 13 + (-5 : ℤ) * x 21 + (18 : ℤ) * x 25 + (47 : ℤ) * x 26 + (81 : ℤ) * x 27 + (115 : ℤ) * x 28 := by
  have r0 := rank5_0067 x h
  have r1 := rank5_0153 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank5_0936 x h
  have r7 := rank5_0978 x h
  linear_combination 1 * r0 + 3 * r1 + 1 * r2 + 1 * r3 + 6 * r4 + 2 * r5 + 1 * r6 + 2 * r7

theorem cut5_0061 (x : Coord) (h : Valid x) : (808998 : ℤ) ≤ (-588 : ℤ) * x 0 + (-408 : ℤ) * x 1 + (-228 : ℤ) * x 2 + (-83 : ℤ) * x 3 + (-26 : ℤ) * x 6 + (-75 : ℤ) * x 7 + (-39 : ℤ) * x 21 + (118 : ℤ) * x 25 + (263 : ℤ) * x 26 + (443 : ℤ) * x 27 + (623 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_111 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 8 * r3 + 13 * r4 + 35 * r5 + 7 * r6 + 8 * r7 + 13 * r8

theorem cut5_0062 (x : Coord) (h : Valid x) : (448046 : ℤ) ≤ (-328 : ℤ) * x 0 + (-226 : ℤ) * x 1 + (-146 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-14 : ℤ) * x 7 + (-13 : ℤ) * x 9 + (-39 : ℤ) * x 21 + (60 : ℤ) * x 25 + (152 : ℤ) * x 26 + (248 : ℤ) * x 27 + (350 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_133 x h
  have r5 := rank_157 x h
  have r6 := rank5_0762 x h
  have r7 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 8 * r3 + 22 * r4 + 1 * r5 + 6 * r6 + 8 * r7

theorem cut5_0063 (x : Coord) (h : Valid x) : (811790 : ℤ) ≤ (-588 : ℤ) * x 0 + (-408 : ℤ) * x 1 + (-228 : ℤ) * x 2 + (-83 : ℤ) * x 3 + (-34 : ℤ) * x 6 + (-75 : ℤ) * x 7 + (-31 : ℤ) * x 21 + (118 : ℤ) * x 25 + (263 : ℤ) * x 26 + (443 : ℤ) * x 27 + (623 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_102 x h
  have r4 := rank_111 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 8 * r3 + 13 * r4 + 35 * r5 + 7 * r6 + 21 * r7

theorem cut5_0064 (x : Coord) (h : Valid x) : (619611 : ℤ) ≤ (-476 : ℤ) * x 0 + (-338 : ℤ) * x 1 + (-200 : ℤ) * x 2 + (-69 : ℤ) * x 3 + (-6 : ℤ) * x 6 + (38 : ℤ) * x 7 + (-45 : ℤ) * x 21 + (82 : ℤ) * x 25 + (200 : ℤ) * x 26 + (338 : ℤ) * x 27 + (476 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_108 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  have r7 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 12 * r2 + 6 * r3 + 28 * r4 + 7 * r5 + 8 * r6 + 6 * r7

theorem cut5_0065 (x : Coord) (h : Valid x) : (2183051 : ℤ) ≤ (-1578 : ℤ) * x 0 + (-1098 : ℤ) * x 1 + (-713 : ℤ) * x 2 + (-233 : ℤ) * x 3 + (-62 : ℤ) * x 6 + (-80 : ℤ) * x 7 + (-137 : ℤ) * x 21 + (322 : ℤ) * x 25 + (713 : ℤ) * x 26 + (1193 : ℤ) * x 27 + (1673 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_109 x h
  have r4 := rank_111 x h
  have r5 := rank_133 x h
  have r6 := rank_142 x h
  have r7 := rank_185 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  have r10 := rank5_0951 x h
  linear_combination 1 * r0 + 1 * r1 + 36 * r2 + 26 * r3 + 5 * r4 + 95 * r5 + 19 * r6 + 19 * r7 + 26 * r8 + 5 * r9 + 7 * r10

theorem cut5_0066 (x : Coord) (h : Valid x) : (1870591 : ℤ) ≤ (-1368 : ℤ) * x 0 + (-954 : ℤ) * x 1 + (-614 : ℤ) * x 2 + (-200 : ℤ) * x 3 + (-45 : ℤ) * x 7 + (-47 : ℤ) * x 10 + (-104 : ℤ) * x 21 + (248 : ℤ) * x 25 + (614 : ℤ) * x 26 + (1028 : ℤ) * x 27 + (1442 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_141 x h
  have r6 := rank_185 x h
  have r7 := rank_191 x h
  have r8 := rank5_0951 x h
  linear_combination 1 * r0 + 1 * r1 + 51 * r2 + 13 * r3 + 74 * r4 + 20 * r5 + 20 * r6 + 20 * r7 + 7 * r8

theorem cut5_0067 (x : Coord) (h : Valid x) : (426445 : ℤ) ≤ (-329 : ℤ) * x 0 + (-233 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-48 : ℤ) * x 3 + (9 : ℤ) * x 6 + (14 : ℤ) * x 7 + (-30 : ℤ) * x 21 + (55 : ℤ) * x 25 + (137 : ℤ) * x 26 + (233 : ℤ) * x 27 + (329 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0348 x h
  have r5 := rank5_0351 x h
  have r6 := rank_136 x h
  have r7 := rank_158 x h
  have r8 := rank_177 x h
  have r9 := rank_180 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 8 * r3 + 5 * r4 + 1 * r5 + 16 * r6 + 7 * r7 + 7 * r8 + 1 * r9

theorem cut5_0068 (x : Coord) (h : Valid x) : (636186 : ℤ) ≤ (-463 : ℤ) * x 0 + (-321 : ℤ) * x 1 + (-205 : ℤ) * x 2 + (-71 : ℤ) * x 3 + (-55 : ℤ) * x 7 + (27 : ℤ) * x 13 + (-42 : ℤ) * x 21 + (86 : ℤ) * x 25 + (206 : ℤ) * x 26 + (348 : ℤ) * x 27 + (490 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0469 x h
  have r6 := rank5_0487 x h
  have r7 := rank_142 x h
  have r8 := rank_158 x h
  have r9 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 3 * r2 + 14 * r3 + 3 * r4 + 1 * r5 + 26 * r6 + 1 * r7 + 7 * r8 + 14 * r9

theorem cut5_0069 (x : Coord) (h : Valid x) : (808970 : ℤ) ≤ (-588 : ℤ) * x 0 + (-408 : ℤ) * x 1 + (-228 : ℤ) * x 2 + (-83 : ℤ) * x 3 + (-25 : ℤ) * x 6 + (-76 : ℤ) * x 7 + (-39 : ℤ) * x 21 + (118 : ℤ) * x 25 + (263 : ℤ) * x 26 + (443 : ℤ) * x 27 + (623 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_110 x h
  have r5 := rank_111 x h
  have r6 := rank5_0483 x h
  have r7 := rank_148 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 8 * r3 + 1 * r4 + 12 * r5 + 35 * r6 + 7 * r7 + 8 * r8 + 13 * r9

theorem cut5_0070 (x : Coord) (h : Valid x) : (629268 : ℤ) ≤ (-463 : ℤ) * x 0 + (-321 : ℤ) * x 1 + (-179 : ℤ) * x 2 + (-71 : ℤ) * x 3 + (-54 : ℤ) * x 7 + (-42 : ℤ) * x 21 + (86 : ℤ) * x 25 + (206 : ℤ) * x 26 + (348 : ℤ) * x 27 + (490 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_142 x h
  have r7 := rank_158 x h
  have r8 := rank_185 x h
  have r9 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 13 * r3 + 3 * r4 + 27 * r5 + 1 * r6 + 7 * r7 + 1 * r8 + 13 * r9

theorem cut5_0071 (x : Coord) (h : Valid x) : (551615 : ℤ) ≤ (-408 : ℤ) * x 0 + (-284 : ℤ) * x 1 + (-160 : ℤ) * x 2 + (-55 : ℤ) * x 3 + (-48 : ℤ) * x 7 + (-16 : ℤ) * x 21 + (-20 : ℤ) * x 22 + (82 : ℤ) * x 25 + (179 : ℤ) * x 26 + (303 : ℤ) * x 27 + (427 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_108 x h
  have r3 := rank_110 x h
  have r4 := rank_111 x h
  have r5 := rank_113 x h
  have r6 := rank5_0483 x h
  have r7 := rank_148 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 5 * r2 + 1 * r3 + 7 * r4 + 8 * r5 + 19 * r6 + 7 * r7 + 5 * r8 + 8 * r9

theorem cut5_0072 (x : Coord) (h : Valid x) : (356700 : ℤ) ≤ (-268 : ℤ) * x 0 + (-186 : ℤ) * x 1 + (-116 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (14 : ℤ) * x 6 + (-15 : ℤ) * x 7 + (-18 : ℤ) * x 21 + (43 : ℤ) * x 25 + (116 : ℤ) * x 26 + (198 : ℤ) * x 27 + (273 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_104 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0351 x h
  have r5 := rank_133 x h
  have r6 := rank_158 x h
  have r7 := rank_177 x h
  have r8 := rank_180 x h
  linear_combination 1 * r0 + 1 * r1 + 6 * r2 + 7 * r3 + 1 * r4 + 12 * r5 + 7 * r6 + 5 * r7 + 1 * r8

theorem cut5_0073 (x : Coord) (h : Valid x) : (523356 : ℤ) ≤ (-406 : ℤ) * x 0 + (-288 : ℤ) * x 1 + (-170 : ℤ) * x 2 + (-59 : ℤ) * x 3 + (35 : ℤ) * x 7 + (8 : ℤ) * x 19 + (-39 : ℤ) * x 21 + (55 : ℤ) * x 25 + (170 : ℤ) * x 26 + (288 : ℤ) * x 27 + (406 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank_147 x h
  have r7 := rank_149 x h
  have r8 := rank_173 x h
  linear_combination 1 * r0 + 1 * r1 + 14 * r2 + 2 * r3 + 22 * r4 + 1 * r5 + 1 * r6 + 6 * r7 + 11 * r8

theorem cut5_0074 (x : Coord) (h : Valid x) : (195877 : ℤ) ≤ (-151 : ℤ) * x 0 + (-107 : ℤ) * x 1 + (-63 : ℤ) * x 2 + (-30 : ℤ) * x 3 + (12 : ℤ) * x 7 + (9 : ℤ) * x 8 + (-13 : ℤ) * x 21 + (22 : ℤ) * x 25 + (63 : ℤ) * x 26 + (107 : ℤ) * x 27 + (151 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0484 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 1 * r3 + 8 * r4 + 3 * r5 + 4 * r6

theorem cut5_0075 (x : Coord) (h : Valid x) : (194922 : ℤ) ≤ (-151 : ℤ) * x 0 + (-107 : ℤ) * x 1 + (-63 : ℤ) * x 2 + (-22 : ℤ) * x 3 + (12 : ℤ) * x 7 + (1 : ℤ) * x 8 + (-14 : ℤ) * x 21 + (23 : ℤ) * x 25 + (63 : ℤ) * x 26 + (107 : ℤ) * x 27 + (151 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 1 * r3 + 8 * r4 + 3 * r5 + 4 * r6

theorem cut5_0076 (x : Coord) (h : Valid x) : (231364 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (15 : ℤ) * x 7 + (1 : ℤ) * x 20 + (-17 : ℤ) * x 21 + (27 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank5_0348 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank_173 x h
  linear_combination 1 * r0 + 1 * r1 + 5 * r2 + 1 * r3 + 10 * r4 + 3 * r5 + 5 * r6

theorem cut5_0077 (x : Coord) (h : Valid x) : (363649 : ℤ) ≤ (-269 : ℤ) * x 0 + (-187 : ℤ) * x 1 + (-105 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-33 : ℤ) * x 7 + (-19 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0078 (x : Coord) (h : Valid x) : (207998 : ℤ) ≤ (-150 : ℤ) * x 0 + (-104 : ℤ) * x 1 + (-65 : ℤ) * x 2 + (-25 : ℤ) * x 3 + (-23 : ℤ) * x 7 + (7 : ℤ) * x 21 + (12 : ℤ) * x 23 + (25 : ℤ) * x 25 + (69 : ℤ) * x 26 + (104 : ℤ) * x 27 + (150 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0074 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0429 x h
  have r5 := rank_123 x h
  have r6 := rank5_0793 x h
  have r7 := rank_191 x h
  linear_combination 1 * r0 + 2 * r1 + 2 * r2 + 5 * r3 + 2 * r4 + 2 * r5 + 7 * r6 + 2 * r7

theorem cut5_0079 (x : Coord) (h : Valid x) : (231338 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (15 : ℤ) * x 7 + (-16 : ℤ) * x 21 + (1 : ℤ) * x 23 + (26 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 5 * r5


end LeapsInBounds.Proofs.Golomb586Case5Direct
