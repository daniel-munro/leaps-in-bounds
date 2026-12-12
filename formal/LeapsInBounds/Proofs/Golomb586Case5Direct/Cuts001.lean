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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank038
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank047
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank085
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank116
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank127
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank128
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank129
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0020 (x : Coord) (h : Valid x) : (11902947 : ℤ) ≤ (-9163 : ℤ) * x 0 + (-6545 : ℤ) * x 1 + (-3927 : ℤ) * x 2 + (-1309 : ℤ) * x 3 + (174 : ℤ) * x 7 + (658 : ℤ) * x 20 + (506 : ℤ) * x 21 + (1309 : ℤ) * x 25 + (3739 : ℤ) * x 26 + (6012 : ℤ) * x 27 + (8546 : ℤ) * x 28 := by
  have r0 := rank5_0020 x h
  have r1 := rank_097 x h
  have r2 := rank5_0197 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank5_0282 x h
  have r6 := rank5_0306 x h
  have r7 := rank_127 x h
  have r8 := rank5_0558 x h
  have r9 := rank5_0563 x h
  have r10 := rank_180 x h
  have r11 := rank5_1021 x h
  have r12 := rank5_1037 x h
  have r13 := rank5_1055 x h
  linear_combination 1 * r0 + 210 * r1 + 92 * r2 + 2 * r3 + 202 * r4 + 1 * r5 + 3 * r6 + 342 * r7 + 87 * r8 + 101 * r9 + 177 * r10 + 3 * r11 + 82 * r12 + 6 * r13

theorem cut5_0021 (x : Coord) (h : Valid x) : (12827550 : ℤ) ≤ (-9515 : ℤ) * x 0 + (-6663 : ℤ) * x 1 + (-4167 : ℤ) * x 2 + (-1530 : ℤ) * x 3 + (-740 : ℤ) * x 7 + (611 : ℤ) * x 17 + (453 : ℤ) * x 21 + (1422 : ℤ) * x 25 + (4167 : ℤ) * x 26 + (6555 : ℤ) * x 27 + (9407 : ℤ) * x 28 := by
  have r0 := rank5_0021 x h
  have r1 := rank5_0070 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_124 x h
  have r6 := rank5_0570 x h
  have r7 := rank_148 x h
  have r8 := rank5_0800 x h
  have r9 := rank5_0885 x h
  have r10 := rank5_0929 x h
  have r11 := rank5_1055 x h
  linear_combination 1 * r0 + 36 * r1 + 87 * r2 + 251 * r3 + 225 * r4 + 320 * r5 + 36 * r6 + 111 * r7 + 108 * r8 + 108 * r9 + 107 * r10 + 36 * r11

theorem cut5_0022 (x : Coord) (h : Valid x) : (977359 : ℤ) ≤ (-722 : ℤ) * x 0 + (-496 : ℤ) * x 1 + (-297 : ℤ) * x 2 + (-90 : ℤ) * x 3 + (-39 : ℤ) * x 7 + (-94 : ℤ) * x 14 + (-18 : ℤ) * x 21 + (128 : ℤ) * x 25 + (318 : ℤ) * x 26 + (542 : ℤ) * x 27 + (768 : ℤ) * x 28 := by
  have r0 := rank5_0022 x h
  have r1 := rank5_0040 x h
  have r2 := rank_092 x h
  have r3 := rank5_0150 x h
  have r4 := rank_100 x h
  have r5 := rank5_0262 x h
  have r6 := rank_112 x h
  have r7 := rank5_0379 x h
  have r8 := rank5_0480 x h
  have r9 := rank_133 x h
  have r10 := rank5_0496 x h
  have r11 := rank5_0696 x h
  have r12 := rank_161 x h
  have r13 := rank5_0945 x h
  have r14 := rank5_0989 x h
  have r15 := rank5_1017 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 13 * r3 + 9 * r4 + 9 * r5 + 5 * r6 + 1 * r7 + 19 * r8 + 5 * r9 + 9 * r10 + 4 * r11 + 16 * r12 + 11 * r13 + 4 * r14 + 2 * r15

theorem cut5_0023 (x : Coord) (h : Valid x) : (465385 : ℤ) ≤ (-362 : ℤ) * x 0 + (-256 : ℤ) * x 1 + (-150 : ℤ) * x 2 + (-45 : ℤ) * x 3 + (29 : ℤ) * x 7 + (-35 : ℤ) * x 14 + (23 : ℤ) * x 21 + (61 : ℤ) * x 25 + (150 : ℤ) * x 26 + (241 : ℤ) * x 27 + (344 : ℤ) * x 28 := by
  have r0 := rank5_0035 x h
  have r1 := rank5_0044 x h
  have r2 := rank5_0149 x h
  have r3 := rank5_0169 x h
  have r4 := rank5_0173 x h
  have r5 := rank_112 x h
  have r6 := rank5_0441 x h
  have r7 := rank_127 x h
  have r8 := rank5_0463 x h
  have r9 := rank_161 x h
  have r10 := rank_191 x h
  have r11 := rank5_0945 x h
  have r12 := rank5_0991 x h
  linear_combination 1 * r0 + 2 * r1 + 3 * r2 + 5 * r3 + 3 * r4 + 4 * r5 + 8 * r6 + 7 * r7 + 3 * r8 + 8 * r9 + 6 * r10 + 2 * r11 + 1 * r12

theorem cut5_0024 (x : Coord) (h : Valid x) : (272583 : ℤ) ≤ (-214 : ℤ) * x 0 + (-152 : ℤ) * x 1 + (-90 : ℤ) * x 2 + (-28 : ℤ) * x 3 + (17 : ℤ) * x 7 + (-7 : ℤ) * x 12 + (22 : ℤ) * x 21 + (29 : ℤ) * x 25 + (79 : ℤ) * x 26 + (141 : ℤ) * x 27 + (203 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank5_0094 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank5_0285 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank5_0838 x h
  have r8 := rank5_0862 x h
  have r9 := rank_175 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 2 * r4 + 11 * r5 + 3 * r6 + 2 * r7 + 3 * r8 + 2 * r9

theorem cut5_0025 (x : Coord) (h : Valid x) : (168763 : ℤ) ≤ (-126 : ℤ) * x 0 + (-88 : ℤ) * x 1 + (-53 : ℤ) * x 2 + (-18 : ℤ) * x 3 + (-5 : ℤ) * x 7 + (-17 : ℤ) * x 19 + (13 : ℤ) * x 21 + (19 : ℤ) * x 25 + (55 : ℤ) * x 26 + (91 : ℤ) * x 27 + (129 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0453 x h
  have r6 := rank5_0835 x h
  have r7 := rank5_0850 x h
  have r8 := rank5_0853 x h
  have r9 := rank_171 x h
  have r10 := rank_194 x h
  have r11 := rank5_0921 x h
  linear_combination 1 * r0 + 2 * r1 + 2 * r2 + 4 * r3 + 1 * r4 + 2 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 2 * r9 + 1 * r10 + 1 * r11

theorem cut5_0026 (x : Coord) (h : Valid x) : (231367 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (16 : ℤ) * x 7 + (-2 : ℤ) * x 12 + (-14 : ℤ) * x 21 + (26 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_158 x h
  have r6 := rank5_0862 x h
  have r7 := rank_173 x h
  have r8 := rank_175 x h
  linear_combination 1 * r0 + 5 * r1 + 1 * r2 + 1 * r3 + 10 * r4 + 3 * r5 + 1 * r6 + 3 * r7 + 1 * r8

theorem cut5_0027 (x : Coord) (h : Valid x) : (812758 : ℤ) ≤ (-620 : ℤ) * x 0 + (-438 : ℤ) * x 1 + (-268 : ℤ) * x 2 + (-86 : ℤ) * x 3 + (29 : ℤ) * x 7 + (-40 : ℤ) * x 12 + (49 : ℤ) * x 21 + (98 : ℤ) * x 25 + (268 : ℤ) * x 26 + (413 : ℤ) * x 27 + (595 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank5_0094 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank5_0285 x h
  have r5 := rank_127 x h
  have r6 := rank5_0708 x h
  have r7 := rank5_0774 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0866 x h
  linear_combination 1 * r0 + 7 * r1 + 6 * r2 + 8 * r3 + 12 * r4 + 25 * r5 + 5 * r6 + 12 * r7 + 7 * r8 + 8 * r9

theorem cut5_0028 (x : Coord) (h : Valid x) : (412888 : ℤ) ≤ (-305 : ℤ) * x 0 + (-213 : ℤ) * x 1 + (-134 : ℤ) * x 2 + (-43 : ℤ) * x 3 + (-13 : ℤ) * x 7 + (-34 : ℤ) * x 19 + (15 : ℤ) * x 21 + (46 : ℤ) * x 25 + (135 : ℤ) * x 26 + (227 : ℤ) * x 27 + (319 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_139 x h
  have r6 := rank5_0850 x h
  have r7 := rank5_0853 x h
  have r8 := rank_171 x h
  have r9 := rank5_0917 x h
  have r10 := rank_194 x h
  linear_combination 1 * r0 + 10 * r1 + 1 * r2 + 12 * r3 + 2 * r4 + 3 * r5 + 1 * r6 + 1 * r7 + 12 * r8 + 2 * r9 + 1 * r10

theorem cut5_0029 (x : Coord) (h : Valid x) : (555865 : ℤ) ≤ (-409 : ℤ) * x 0 + (-285 : ℤ) * x 1 + (-161 : ℤ) * x 2 + (-59 : ℤ) * x 3 + (-53 : ℤ) * x 7 + (-23 : ℤ) * x 15 + (31 : ℤ) * x 21 + (82 : ℤ) * x 25 + (183 : ℤ) * x 26 + (285 : ℤ) * x 27 + (409 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_110 x h
  have r4 := rank5_0225 x h
  have r5 := rank_113 x h
  have r6 := rank5_0438 x h
  have r7 := rank_123 x h
  have r8 := rank_142 x h
  have r9 := rank5_0734 x h
  have r10 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 8 * r2 + 3 * r3 + 3 * r4 + 4 * r5 + 17 * r6 + 5 * r7 + 3 * r8 + 3 * r9 + 14 * r10

theorem cut5_0030 (x : Coord) (h : Valid x) : (556505 : ℤ) ≤ (-409 : ℤ) * x 0 + (-285 : ℤ) * x 1 + (-161 : ℤ) * x 2 + (-59 : ℤ) * x 3 + (-53 : ℤ) * x 7 + (-23 : ℤ) * x 15 + (26 : ℤ) * x 21 + (82 : ℤ) * x 25 + (183 : ℤ) * x 26 + (290 : ℤ) * x 27 + (409 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_110 x h
  have r4 := rank5_0225 x h
  have r5 := rank_113 x h
  have r6 := rank5_0438 x h
  have r7 := rank5_0458 x h
  have r8 := rank_142 x h
  have r9 := rank5_0734 x h
  have r10 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 8 * r2 + 3 * r3 + 3 * r4 + 4 * r5 + 17 * r6 + 5 * r7 + 3 * r8 + 3 * r9 + 14 * r10

theorem cut5_0031 (x : Coord) (h : Valid x) : (223731 : ℤ) ≤ (-172 : ℤ) * x 0 + (-122 : ℤ) * x 1 + (-72 : ℤ) * x 2 + (-30 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (18 : ℤ) * x 13 + (22 : ℤ) * x 21 + (23 : ℤ) * x 25 + (64 : ℤ) * x 26 + (114 : ℤ) * x 27 + (161 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_101 x h
  have r2 := rank5_0177 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0390 x h
  have r5 := rank5_0404 x h
  have r6 := rank5_0680 x h
  have r7 := rank5_0714 x h
  have r8 := rank_181 x h
  linear_combination 1 * r0 + 3 * r1 + 2 * r2 + 3 * r3 + 5 * r4 + 3 * r5 + 2 * r6 + 1 * r7 + 5 * r8

theorem cut5_0032 (x : Coord) (h : Valid x) : (1486205 : ℤ) ≤ (-1128 : ℤ) * x 0 + (-792 : ℤ) * x 1 + (-477 : ℤ) * x 2 + (-157 : ℤ) * x 3 + (-125 : ℤ) * x 7 + (86 : ℤ) * x 10 + (140 : ℤ) * x 21 + (141 : ℤ) * x 25 + (456 : ℤ) * x 26 + (776 : ℤ) * x 27 + (1080 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_094 x h
  have r2 := rank_102 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank5_0289 x h
  have r6 := rank_119 x h
  have r7 := rank_148 x h
  have r8 := rank_181 x h
  have r9 := rank5_1029 x h
  linear_combination 1 * r0 + 6 * r1 + 32 * r2 + 32 * r3 + 1 * r4 + 16 * r5 + 21 * r6 + 27 * r7 + 16 * r8 + 16 * r9

theorem cut5_0033 (x : Coord) (h : Valid x) : (225445 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (12 : ℤ) * x 7 + (11 : ℤ) * x 14 + (15 : ℤ) * x 21 + (23 : ℤ) * x 25 + (65 : ℤ) * x 26 + (117 : ℤ) * x 27 + (164 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0377 x h
  have r4 := rank_121 x h
  have r5 := rank_151 x h
  have r6 := rank_167 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 8 * r3 + 2 * r4 + 3 * r5 + 5 * r6

theorem cut5_0034 (x : Coord) (h : Valid x) : (221695 : ℤ) ≤ (-164 : ℤ) * x 0 + (-112 : ℤ) * x 1 + (-60 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (-15 : ℤ) * x 7 + (-18 : ℤ) * x 9 + (5 : ℤ) * x 21 + (26 : ℤ) * x 25 + (75 : ℤ) * x 26 + (117 : ℤ) * x 27 + (169 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_123 x h
  have r4 := rank_157 x h
  have r5 := rank5_0863 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 5 * r5

theorem cut5_0035 (x : Coord) (h : Valid x) : (222652 : ℤ) ≤ (-164 : ℤ) * x 0 + (-112 : ℤ) * x 1 + (-60 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (-18 : ℤ) * x 7 + (-18 : ℤ) * x 9 + (8 : ℤ) * x 21 + (26 : ℤ) * x 25 + (75 : ℤ) * x 26 + (117 : ℤ) * x 27 + (169 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_123 x h
  have r4 := rank5_0713 x h
  have r5 := rank5_0863 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 5 * r5

theorem cut5_0036 (x : Coord) (h : Valid x) : (222975 : ℤ) ≤ (-164 : ℤ) * x 0 + (-112 : ℤ) * x 1 + (-60 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (-15 : ℤ) * x 7 + (-18 : ℤ) * x 9 + (-5 : ℤ) * x 21 + (26 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (169 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0458 x h
  have r4 := rank_157 x h
  have r5 := rank5_0863 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 5 * r5

theorem cut5_0037 (x : Coord) (h : Valid x) : (247435 : ℤ) ≤ (-184 : ℤ) * x 0 + (-131 : ℤ) * x 1 + (-81 : ℤ) * x 2 + (-31 : ℤ) * x 3 + (-12 : ℤ) * x 7 + (8 : ℤ) * x 13 + (24 : ℤ) * x 21 + (25 : ℤ) * x 25 + (72 : ℤ) * x 26 + (128 : ℤ) * x 27 + (182 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_101 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank5_0387 x h
  have r5 := rank_120 x h
  have r6 := rank_148 x h
  have r7 := rank5_0679 x h
  have r8 := rank_181 x h
  linear_combination 1 * r0 + 6 * r1 + 2 * r2 + 1 * r3 + 6 * r4 + 3 * r5 + 1 * r6 + 2 * r7 + 6 * r8

theorem cut5_0038 (x : Coord) (h : Valid x) : (629268 : ℤ) ≤ (-490 : ℤ) * x 0 + (-348 : ℤ) * x 1 + (-206 : ℤ) * x 2 + (-86 : ℤ) * x 3 + (42 : ℤ) * x 7 + (54 : ℤ) * x 21 + (71 : ℤ) * x 25 + (179 : ℤ) * x 26 + (321 : ℤ) * x 27 + (463 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank5_0085 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_121 x h
  have r6 := rank_142 x h
  have r7 := rank_158 x h
  have r8 := rank_174 x h
  have r9 := rank_176 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 13 * r3 + 3 * r4 + 27 * r5 + 1 * r6 + 7 * r7 + 1 * r8 + 13 * r9

theorem cut5_0039 (x : Coord) (h : Valid x) : (192615 : ℤ) ≤ (-151 : ℤ) * x 0 + (-107 : ℤ) * x 1 + (-63 : ℤ) * x 2 + (-19 : ℤ) * x 3 + (16 : ℤ) * x 7 + (-12 : ℤ) * x 14 + (6 : ℤ) * x 21 + (23 : ℤ) * x 25 + (63 : ℤ) * x 26 + (100 : ℤ) * x 27 + (144 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank5_0149 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_112 x h
  have r5 := rank5_0441 x h
  have r6 := rank_127 x h
  have r7 := rank5_0497 x h
  have r8 := rank_161 x h
  have r9 := rank5_0860 x h
  have r10 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 3 * r2 + 1 * r3 + 1 * r4 + 3 * r5 + 4 * r6 + 1 * r7 + 3 * r8 + 3 * r9 + 1 * r10


end LeapsInBounds.Proofs.Golomb586Case5Direct
