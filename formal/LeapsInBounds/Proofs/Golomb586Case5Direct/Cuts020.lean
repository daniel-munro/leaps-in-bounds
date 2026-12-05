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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0400 (x : Coord) (h : Valid x) : (1042476 : ℤ) ≤ (-807 : ℤ) * x 0 + (-573 : ℤ) * x 1 + (-339 : ℤ) * x 2 + (-134 : ℤ) * x 3 + (-10 : ℤ) * x 7 + (102 : ℤ) * x 13 + (31 : ℤ) * x 21 + (105 : ℤ) * x 25 + (339 : ℤ) * x 26 + (526 : ℤ) * x 27 + (760 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank5_0178 x h
  have r4 := rank5_0235 x h
  have r5 := rank5_0271 x h
  have r6 := rank5_0425 x h
  have r7 := rank5_0445 x h
  have r8 := rank5_0574 x h
  have r9 := rank5_0668 x h
  have r10 := rank5_0669 x h
  have r11 := rank5_0782 x h
  have r12 := rank_181 x h
  linear_combination 3 * r0 + 9 * r1 + 9 * r2 + 6 * r3 + 9 * r4 + 10 * r5 + 27 * r6 + 3 * r7 + 6 * r8 + 4 * r9 + 8 * r10 + 2 * r11 + 21 * r12

theorem cut5_0401 (x : Coord) (h : Valid x) : (471082 : ℤ) ≤ (-362 : ℤ) * x 0 + (-254 : ℤ) * x 1 + (-150 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (21 : ℤ) * x 7 + (-43 : ℤ) * x 15 + (-5 : ℤ) * x 21 + (61 : ℤ) * x 25 + (150 : ℤ) * x 26 + (258 : ℤ) * x 27 + (366 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0226 x h
  have r3 := rank5_0260 x h
  have r4 := rank5_0276 x h
  have r5 := rank5_0499 x h
  have r6 := rank5_0502 x h
  have r7 := rank5_0503 x h
  have r8 := rank5_0533 x h
  have r9 := rank5_0633 x h
  have r10 := rank5_0730 x h
  have r11 := rank_189 x h
  have r12 := rank_191 x h
  have r13 := rank_198 x h
  linear_combination 3 * r0 + 10 * r1 + 1 * r2 + 3 * r3 + 4 * r4 + 7 * r5 + 4 * r6 + 3 * r7 + 2 * r8 + 1 * r9 + 7 * r10 + 2 * r11 + 2 * r12 + 5 * r13

theorem cut5_0402 (x : Coord) (h : Valid x) : (797116 : ℤ) ≤ (-601 : ℤ) * x 0 + (-423 : ℤ) * x 1 + (-249 : ℤ) * x 2 + (-77 : ℤ) * x 3 + (-53 : ℤ) * x 6 + (32 : ℤ) * x 7 + (-26 : ℤ) * x 21 + (106 : ℤ) * x 25 + (255 : ℤ) * x 26 + (429 : ℤ) * x 27 + (607 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0214 x h
  have r3 := rank5_0224 x h
  have r4 := rank5_0267 x h
  have r5 := rank_136 x h
  have r6 := rank5_0585 x h
  have r7 := rank_148 x h
  have r8 := rank_191 x h
  have r9 := rank5_0951 x h
  linear_combination 3 * r0 + 13 * r1 + 6 * r2 + 4 * r3 + 6 * r4 + 27 * r5 + 4 * r6 + 7 * r7 + 14 * r8 + 5 * r9

theorem cut5_0403 (x : Coord) (h : Valid x) : (1517741 : ℤ) ≤ (-1092 : ℤ) * x 0 + (-758 : ℤ) * x 1 + (-489 : ℤ) * x 2 + (-155 : ℤ) * x 3 + (-71 : ℤ) * x 6 + (-66 : ℤ) * x 7 + (-64 : ℤ) * x 21 + (226 : ℤ) * x 25 + (489 : ℤ) * x 26 + (823 : ℤ) * x 27 + (1157 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0158 x h
  have r2 := rank_111 x h
  have r3 := rank5_0224 x h
  have r4 := rank_133 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  have r8 := rank5_0951 x h
  linear_combination 3 * r0 + 15 * r1 + 24 * r2 + 8 * r3 + 65 * r4 + 8 * r5 + 5 * r6 + 32 * r7 + 7 * r8

theorem cut5_0404 (x : Coord) (h : Valid x) : (1555985 : ℤ) ≤ (-1186 : ℤ) * x 0 + (-858 : ℤ) * x 1 + (-510 : ℤ) * x 2 + (-181 : ℤ) * x 3 + (-44 : ℤ) * x 7 + (113 : ℤ) * x 12 + (89 : ℤ) * x 21 + (162 : ℤ) * x 25 + (483 : ℤ) * x 26 + (792 : ℤ) * x 27 + (1140 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0160 x h
  have r2 := rank5_0194 x h
  have r3 := rank_115 x h
  have r4 := rank_121 x h
  have r5 := rank5_0580 x h
  have r6 := rank_148 x h
  have r7 := rank5_0788 x h
  have r8 := rank_181 x h
  linear_combination 3 * r0 + 19 * r1 + 19 * r2 + 36 * r3 + 27 * r4 + 19 * r5 + 12 * r6 + 20 * r7 + 19 * r8

theorem cut5_0405 (x : Coord) (h : Valid x) : (443680 : ℤ) ≤ (-359 : ℤ) * x 0 + (-253 : ℤ) * x 1 + (-147 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (50 : ℤ) * x 6 + (-13 : ℤ) * x 7 + (19 : ℤ) * x 21 + (41 : ℤ) * x 25 + (145 : ℤ) * x 26 + (230 : ℤ) * x 27 + (328 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 21 * r1 + 8 * r2 + 2 * r3 + 12 * r4 + 7 * r5

theorem cut5_0406 (x : Coord) (h : Valid x) : (443940 : ℤ) ≤ (-359 : ℤ) * x 0 + (-253 : ℤ) * x 1 + (-147 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (50 : ℤ) * x 6 + (-13 : ℤ) * x 7 + (17 : ℤ) * x 21 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (230 : ℤ) * x 27 + (328 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 21 * r1 + 8 * r2 + 2 * r3 + 12 * r4 + 7 * r5

theorem cut5_0407 (x : Coord) (h : Valid x) : (443940 : ℤ) ≤ (-357 : ℤ) * x 0 + (-251 : ℤ) * x 1 + (-147 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (50 : ℤ) * x 6 + (-17 : ℤ) * x 7 + (13 : ℤ) * x 21 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (232 : ℤ) * x 27 + (330 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank_133 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 21 * r1 + 8 * r2 + 2 * r3 + 12 * r4 + 7 * r5

theorem cut5_0408 (x : Coord) (h : Valid x) : (444466 : ℤ) ≤ (-359 : ℤ) * x 0 + (-253 : ℤ) * x 1 + (-147 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (50 : ℤ) * x 6 + (-13 : ℤ) * x 7 + (13 : ℤ) * x 21 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (232 : ℤ) * x 27 + (330 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank_136 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 21 * r1 + 8 * r2 + 2 * r3 + 12 * r4 + 7 * r5

theorem cut5_0409 (x : Coord) (h : Valid x) : (2617812 : ℤ) ≤ (-1876 : ℤ) * x 0 + (-1304 : ℤ) * x 1 + (-846 : ℤ) * x 2 + (-274 : ℤ) * x 3 + (-127 : ℤ) * x 6 + (-115 : ℤ) * x 7 + (-99 : ℤ) * x 21 + (401 : ℤ) * x 25 + (846 : ℤ) * x 26 + (1411 : ℤ) * x 27 + (1983 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0158 x h
  have r2 := rank_111 x h
  have r3 := rank5_0224 x h
  have r4 := rank_133 x h
  have r5 := rank5_0585 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_191 x h
  linear_combination 3 * r0 + 22 * r1 + 45 * r2 + 15 * r3 + 107 * r4 + 7 * r5 + 8 * r6 + 12 * r7 + 67 * r8

theorem cut5_0410 (x : Coord) (h : Valid x) : (443170 : ℤ) ≤ (-332 : ℤ) * x 0 + (-226 : ℤ) * x 1 + (-145 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (-19 : ℤ) * x 7 + (17 : ℤ) * x 21 + (-50 : ℤ) * x 22 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (251 : ℤ) * x 27 + (357 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank_123 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 25 * r1 + 4 * r2 + 2 * r3 + 12 * r4 + 7 * r5

theorem cut5_0411 (x : Coord) (h : Valid x) : (443944 : ℤ) ≤ (-334 : ℤ) * x 0 + (-228 : ℤ) * x 1 + (-147 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (-13 : ℤ) * x 7 + (17 : ℤ) * x 21 + (-50 : ℤ) * x 22 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (251 : ℤ) * x 27 + (357 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 25 * r1 + 4 * r2 + 2 * r3 + 12 * r4 + 7 * r5

theorem cut5_0412 (x : Coord) (h : Valid x) : (443426 : ℤ) ≤ (-332 : ℤ) * x 0 + (-226 : ℤ) * x 1 + (-145 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (-19 : ℤ) * x 7 + (15 : ℤ) * x 21 + (-50 : ℤ) * x 22 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (253 : ℤ) * x 27 + (357 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank5_0458 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 25 * r1 + 4 * r2 + 2 * r3 + 12 * r4 + 7 * r5

theorem cut5_0413 (x : Coord) (h : Valid x) : (443684 : ℤ) ≤ (-332 : ℤ) * x 0 + (-226 : ℤ) * x 1 + (-145 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (-19 : ℤ) * x 7 + (13 : ℤ) * x 21 + (-50 : ℤ) * x 22 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (253 : ℤ) * x 27 + (359 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 25 * r1 + 4 * r2 + 2 * r3 + 12 * r4 + 7 * r5

theorem cut5_0414 (x : Coord) (h : Valid x) : (443944 : ℤ) ≤ (-332 : ℤ) * x 0 + (-226 : ℤ) * x 1 + (-147 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (-17 : ℤ) * x 7 + (13 : ℤ) * x 21 + (-50 : ℤ) * x 22 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (253 : ℤ) * x 27 + (359 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 25 * r1 + 4 * r2 + 2 * r3 + 12 * r4 + 7 * r5

theorem cut5_0415 (x : Coord) (h : Valid x) : (444470 : ℤ) ≤ (-334 : ℤ) * x 0 + (-228 : ℤ) * x 1 + (-147 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (-13 : ℤ) * x 7 + (13 : ℤ) * x 21 + (-50 : ℤ) * x 22 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (253 : ℤ) * x 27 + (359 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0266 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 25 * r1 + 4 * r2 + 2 * r3 + 12 * r4 + 7 * r5

theorem cut5_0416 (x : Coord) (h : Valid x) : (981099 : ℤ) ≤ (-774 : ℤ) * x 0 + (-544 : ℤ) * x 1 + (-324 : ℤ) * x 2 + (-94 : ℤ) * x 3 + (94 : ℤ) * x 6 + (-46 : ℤ) * x 7 + (14 : ℤ) * x 21 + (100 : ℤ) * x 25 + (324 : ℤ) * x 26 + (518 : ℤ) * x 27 + (732 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_104 x h
  have r3 := rank5_0238 x h
  have r4 := rank5_0246 x h
  have r5 := rank5_0299 x h
  have r6 := rank_133 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_173 x h
  have r10 := rank_191 x h
  linear_combination 3 * r0 + 3 * r1 + 3 * r2 + 36 * r3 + 16 * r4 + 3 * r5 + 10 * r6 + 3 * r7 + 21 * r8 + 14 * r9 + 3 * r10

theorem cut5_0417 (x : Coord) (h : Valid x) : (1369313 : ℤ) ≤ (-1044 : ℤ) * x 0 + (-730 : ℤ) * x 1 + (-416 : ℤ) * x 2 + (-136 : ℤ) * x 3 + (64 : ℤ) * x 6 + (-104 : ℤ) * x 7 + (-28 : ℤ) * x 21 + (142 : ℤ) * x 25 + (450 : ℤ) * x 26 + (764 : ℤ) * x 27 + (1038 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_104 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0299 x h
  have r5 := rank5_0483 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_173 x h
  have r9 := rank_177 x h
  have r10 := rank_191 x h
  linear_combination 3 * r0 + 3 * r1 + 21 * r2 + 40 * r3 + 3 * r4 + 34 * r5 + 3 * r6 + 21 * r7 + 8 * r8 + 18 * r9 + 3 * r10

theorem cut5_0418 (x : Coord) (h : Valid x) : (600374 : ℤ) ≤ (-462 : ℤ) * x 0 + (-322 : ℤ) * x 1 + (-182 : ℤ) * x 2 + (-59 : ℤ) * x 3 + (37 : ℤ) * x 5 + (-51 : ℤ) * x 7 + (-13 : ℤ) * x 21 + (61 : ℤ) * x 25 + (195 : ℤ) * x 26 + (335 : ℤ) * x 27 + (461 : ℤ) * x 28 := by
  have r0 := rank5_0074 x h
  have r1 := rank5_0128 x h
  have r2 := rank5_0156 x h
  have r3 := rank5_0159 x h
  have r4 := rank_115 x h
  have r5 := rank5_0360 x h
  have r6 := rank5_0483 x h
  have r7 := rank5_0623 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0870 x h
  have r10 := rank5_0920 x h
  have r11 := rank5_0956 x h
  have r12 := rank5_0957 x h
  linear_combination 3 * r0 + 1 * r1 + 12 * r2 + 4 * r3 + 9 * r4 + 2 * r5 + 13 * r6 + 13 * r7 + 7 * r8 + 2 * r9 + 2 * r10 + 1 * r11 + 1 * r12

theorem cut5_0419 (x : Coord) (h : Valid x) : (445027 : ℤ) ≤ (-357 : ℤ) * x 0 + (-251 : ℤ) * x 1 + (-145 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (50 : ℤ) * x 6 + (-22 : ℤ) * x 7 + (13 : ℤ) * x 21 + (41 : ℤ) * x 25 + (147 : ℤ) * x 26 + (235 : ℤ) * x 27 + (330 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank5_0238 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0250 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_175 x h
  linear_combination 3 * r0 + 18 * r1 + 8 * r2 + 3 * r3 + 2 * r4 + 12 * r5 + 4 * r6 + 3 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
