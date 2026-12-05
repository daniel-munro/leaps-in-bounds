/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank090
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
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

theorem cut5_0040 (x : Coord) (h : Valid x) : (118656 : ℤ) ≤ (-94 : ℤ) * x 0 + (-66 : ℤ) * x 1 + (-38 : ℤ) * x 2 + (-12 : ℤ) * x 3 + (11 : ℤ) * x 7 + (-7 : ℤ) * x 9 + (8 : ℤ) * x 21 + (14 : ℤ) * x 25 + (34 : ℤ) * x 26 + (61 : ℤ) * x 27 + (89 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_121 x h
  have r4 := rank5_0453 x h
  have r5 := rank_157 x h
  have r6 := rank5_0850 x h
  have r7 := rank5_0921 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 5 * r3 + 1 * r4 + 2 * r5 + 1 * r6 + 1 * r7

theorem cut5_0041 (x : Coord) (h : Valid x) : (584919 : ℤ) ≤ (-449 : ℤ) * x 0 + (-315 : ℤ) * x 1 + (-185 : ℤ) * x 2 + (-58 : ℤ) * x 3 + (53 : ℤ) * x 7 + (-45 : ℤ) * x 9 + (-49 : ℤ) * x 21 + (70 : ℤ) * x 25 + (192 : ℤ) * x 26 + (326 : ℤ) * x 27 + (460 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank5_0095 x h
  have r2 := rank_097 x h
  have r3 := rank_136 x h
  have r4 := rank_157 x h
  have r5 := rank5_0850 x h
  have r6 := rank_171 x h
  linear_combination 1 * r0 + 3 * r1 + 14 * r2 + 29 * r3 + 9 * r4 + 7 * r5 + 4 * r6

theorem cut5_0042 (x : Coord) (h : Valid x) : (223808 : ℤ) ≤ (-174 : ℤ) * x 0 + (-122 : ℤ) * x 1 + (-70 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (16 : ℤ) * x 7 + (-18 : ℤ) * x 9 + (15 : ℤ) * x 21 + (26 : ℤ) * x 25 + (65 : ℤ) * x 26 + (117 : ℤ) * x 27 + (168 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_157 x h
  have r5 := rank5_0819 x h
  have r6 := rank5_0863 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 1 * r5 + 4 * r6

theorem cut5_0043 (x : Coord) (h : Valid x) : (231338 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (16 : ℤ) * x 7 + (-15 : ℤ) * x 21 + (26 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 5 * r5

theorem cut5_0044 (x : Coord) (h : Valid x) : (224397 : ℤ) ≤ (-174 : ℤ) * x 0 + (-122 : ℤ) * x 1 + (-70 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (15 : ℤ) * x 7 + (-19 : ℤ) * x 9 + (17 : ℤ) * x 21 + (26 : ℤ) * x 25 + (65 : ℤ) * x 26 + (117 : ℤ) * x 27 + (168 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_121 x h
  have r4 := rank_157 x h
  have r5 := rank5_0722 x h
  have r6 := rank5_0819 x h
  have r7 := rank5_0863 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 2 * r4 + 1 * r5 + 1 * r6 + 4 * r7

theorem cut5_0045 (x : Coord) (h : Valid x) : (412862 : ℤ) ≤ (-305 : ℤ) * x 0 + (-213 : ℤ) * x 1 + (-134 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (-13 : ℤ) * x 7 + (-33 : ℤ) * x 19 + (27 : ℤ) * x 21 + (46 : ℤ) * x 25 + (135 : ℤ) * x 26 + (222 : ℤ) * x 27 + (314 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank5_0453 x h
  have r6 := rank5_0850 x h
  have r7 := rank_171 x h
  have r8 := rank5_0921 x h
  linear_combination 1 * r0 + 8 * r1 + 3 * r2 + 12 * r3 + 2 * r4 + 3 * r5 + 1 * r6 + 13 * r7 + 3 * r8

theorem cut5_0046 (x : Coord) (h : Valid x) : (304816 : ℤ) ≤ (-234 : ℤ) * x 0 + (-166 : ℤ) * x 1 + (-99 : ℤ) * x 2 + (-31 : ℤ) * x 3 + (14 : ℤ) * x 7 + (-12 : ℤ) * x 19 + (-13 : ℤ) * x 21 + (37 : ℤ) * x 25 + (102 : ℤ) * x 26 + (167 : ℤ) * x 27 + (235 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_139 x h
  have r5 := rank5_0761 x h
  have r6 := rank5_0851 x h
  have r7 := rank_173 x h
  have r8 := rank_185 x h
  linear_combination 1 * r0 + 8 * r1 + 3 * r2 + 8 * r3 + 3 * r4 + 3 * r5 + 1 * r6 + 4 * r7 + 3 * r8

theorem cut5_0047 (x : Coord) (h : Valid x) : (301473 : ℤ) ≤ (-234 : ℤ) * x 0 + (-166 : ℤ) * x 1 + (-99 : ℤ) * x 2 + (-31 : ℤ) * x 3 + (14 : ℤ) * x 7 + (-9 : ℤ) * x 19 + (9 : ℤ) * x 21 + (34 : ℤ) * x 25 + (102 : ℤ) * x 26 + (156 : ℤ) * x 27 + (224 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0762 x h
  have r5 := rank5_0851 x h
  have r6 := rank_173 x h
  linear_combination 1 * r0 + 8 * r1 + 3 * r2 + 11 * r3 + 3 * r4 + 1 * r5 + 7 * r6

theorem cut5_0048 (x : Coord) (h : Valid x) : (678980 : ℤ) ≤ (-489 : ℤ) * x 0 + (-345 : ℤ) * x 1 + (-223 : ℤ) * x 2 + (-75 : ℤ) * x 3 + (-47 : ℤ) * x 5 + (-18 : ℤ) * x 7 + (71 : ℤ) * x 21 + (85 : ℤ) * x 25 + (213 : ℤ) * x 26 + (339 : ℤ) * x 27 + (489 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank5_0095 x h
  have r2 := rank5_0098 x h
  have r3 := rank_100 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0339 x h
  have r6 := rank5_0396 x h
  have r7 := rank_120 x h
  have r8 := rank5_0777 x h
  have r9 := rank5_0796 x h
  have r10 := rank_180 x h
  have r11 := rank5_0979 x h
  have r12 := rank5_1048 x h
  linear_combination 1 * r0 + 10 * r1 + 1 * r2 + 4 * r3 + 18 * r4 + 1 * r5 + 4 * r6 + 6 * r7 + 22 * r8 + 2 * r9 + 4 * r10 + 1 * r11 + 1 * r12

theorem cut5_0049 (x : Coord) (h : Valid x) : (359716 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (24 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0050 (x : Coord) (h : Valid x) : (903319 : ℤ) ≤ (-668 : ℤ) * x 0 + (-480 : ℤ) * x 1 + (-296 : ℤ) * x 2 + (-97 : ℤ) * x 3 + (-46 : ℤ) * x 7 + (99 : ℤ) * x 21 + (-22 : ℤ) * x 23 + (97 : ℤ) * x 25 + (282 : ℤ) * x 26 + (466 : ℤ) * x 27 + (665 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank5_0285 x h
  have r4 := rank_120 x h
  have r5 := rank_148 x h
  have r6 := rank5_0741 x h
  have r7 := rank5_0777 x h
  have r8 := rank5_0831 x h
  have r9 := rank_180 x h
  have r10 := rank5_1055 x h
  linear_combination 1 * r0 + 13 * r1 + 12 * r2 + 24 * r3 + 14 * r4 + 4 * r5 + 3 * r6 + 18 * r7 + 3 * r8 + 6 * r9 + 3 * r10

theorem cut5_0051 (x : Coord) (h : Valid x) : (83706 : ℤ) ≤ (-64 : ℤ) * x 0 + (-44 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-10 : ℤ) * x 7 + (3 : ℤ) * x 21 + (9 : ℤ) * x 25 + (27 : ℤ) * x 26 + (44 : ℤ) * x 27 + (64 : ℤ) * x 28 := by
  have r0 := rank5_0045 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0438 x h
  have r4 := rank_123 x h
  have r5 := rank_146 x h
  have r6 := rank_198 x h
  have r7 := rank5_0957 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 1 * r3 + 2 * r4 + 1 * r5 + 1 * r6 + 1 * r7

theorem cut5_0052 (x : Coord) (h : Valid x) : (1488949 : ℤ) ≤ (-1128 : ℤ) * x 0 + (-813 : ℤ) * x 1 + (-477 : ℤ) * x 2 + (-157 : ℤ) * x 3 + (-105 : ℤ) * x 7 + (87 : ℤ) * x 10 + (140 : ℤ) * x 21 + (141 : ℤ) * x 25 + (456 : ℤ) * x 26 + (776 : ℤ) * x 27 + (1080 : ℤ) * x 28 := by
  have r0 := rank5_0045 x h
  have r1 := rank_094 x h
  have r2 := rank_102 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank5_0289 x h
  have r6 := rank_120 x h
  have r7 := rank_148 x h
  have r8 := rank_181 x h
  have r9 := rank5_1029 x h
  linear_combination 1 * r0 + 6 * r1 + 32 * r2 + 32 * r3 + 1 * r4 + 16 * r5 + 21 * r6 + 27 * r7 + 16 * r8 + 16 * r9

theorem cut5_0053 (x : Coord) (h : Valid x) : (780177 : ℤ) ≤ (-605 : ℤ) * x 0 + (-429 : ℤ) * x 1 + (-253 : ℤ) * x 2 + (-77 : ℤ) * x 3 + (21 : ℤ) * x 7 + (-44 : ℤ) * x 18 + (76 : ℤ) * x 21 + (93 : ℤ) * x 25 + (230 : ℤ) * x 26 + (406 : ℤ) * x 27 + (582 : ℤ) * x 28 := by
  have r0 := rank5_0047 x h
  have r1 := rank5_0048 x h
  have r2 := rank_100 x h
  have r3 := rank5_0189 x h
  have r4 := rank5_0191 x h
  have r5 := rank_113 x h
  have r6 := rank5_0285 x h
  have r7 := rank5_0320 x h
  have r8 := rank_121 x h
  have r9 := rank5_0659 x h
  have r10 := rank_148 x h
  have r11 := rank_187 x h
  have r12 := rank5_1055 x h
  linear_combination 1 * r0 + 2 * r1 + 6 * r2 + 2 * r3 + 10 * r4 + 10 * r5 + 3 * r6 + 2 * r7 + 23 * r8 + 2 * r9 + 9 * r10 + 16 * r11 + 2 * r12

theorem cut5_0054 (x : Coord) (h : Valid x) : (84216 : ℤ) ≤ (-64 : ℤ) * x 0 + (-47 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-9 : ℤ) * x 3 + (9 : ℤ) * x 21 + (-3 : ℤ) * x 24 + (9 : ℤ) * x 25 + (24 : ℤ) * x 26 + (44 : ℤ) * x 27 + (64 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_120 x h
  have r4 := rank_144 x h
  have r5 := rank5_0921 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0055 (x : Coord) (h : Valid x) : (84603 : ℤ) ≤ (-67 : ℤ) * x 0 + (-47 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-9 : ℤ) * x 3 + (3 : ℤ) * x 7 + (9 : ℤ) * x 21 + (-3 : ℤ) * x 24 + (9 : ℤ) * x 25 + (24 : ℤ) * x 26 + (44 : ℤ) * x 27 + (64 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_144 x h
  have r5 := rank5_0921 x h
  linear_combination 1 * r0 + 2 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0056 (x : Coord) (h : Valid x) : (363969 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (18 : ℤ) * x 7 + (34 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank5_0051 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_176 x h
  have r8 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 8 * r2 + 1 * r3 + 3 * r4 + 14 * r5 + 4 * r6 + 8 * r7 + 1 * r8

theorem cut5_0057 (x : Coord) (h : Valid x) : (231367 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (14 : ℤ) * x 7 + (2 : ℤ) * x 16 + (-16 : ℤ) * x 21 + (26 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank5_0840 x h
  have r7 := rank_173 x h
  have r8 := rank_177 x h
  linear_combination 1 * r0 + 5 * r1 + 1 * r2 + 1 * r3 + 10 * r4 + 3 * r5 + 1 * r6 + 3 * r7 + 1 * r8

theorem cut5_0058 (x : Coord) (h : Valid x) : (149214 : ℤ) ≤ (-115 : ℤ) * x 0 + (-81 : ℤ) * x 1 + (-47 : ℤ) * x 2 + (-18 : ℤ) * x 3 + (5 : ℤ) * x 7 + (4 : ℤ) * x 15 + (-9 : ℤ) * x 21 + (18 : ℤ) * x 25 + (47 : ℤ) * x 26 + (81 : ℤ) * x 27 + (115 : ℤ) * x 28 := by
  have r0 := rank5_0061 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank5_0926 x h
  have r7 := rank5_0960 x h
  linear_combination 1 * r0 + 3 * r1 + 1 * r2 + 1 * r3 + 6 * r4 + 2 * r5 + 1 * r6 + 2 * r7

theorem cut5_0059 (x : Coord) (h : Valid x) : (146843 : ℤ) ≤ (-115 : ℤ) * x 0 + (-81 : ℤ) * x 1 + (-47 : ℤ) * x 2 + (-15 : ℤ) * x 3 + (9 : ℤ) * x 7 + (-7 : ℤ) * x 13 + (7 : ℤ) * x 21 + (18 : ℤ) * x 25 + (47 : ℤ) * x 26 + (75 : ℤ) * x 27 + (109 : ℤ) * x 28 := by
  have r0 := rank5_0067 x h
  have r1 := rank5_0153 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_158 x h
  have r6 := rank5_0936 x h
  have r7 := rank5_0978 x h
  linear_combination 1 * r0 + 3 * r1 + 1 * r2 + 1 * r3 + 6 * r4 + 2 * r5 + 1 * r6 + 2 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
