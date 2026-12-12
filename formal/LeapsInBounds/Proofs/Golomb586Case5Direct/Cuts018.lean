/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank121
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank124
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0360 (x : Coord) (h : Valid x) : (589774 : ℤ) ≤ (-428 : ℤ) * x 0 + (-300 : ℤ) * x 1 + (-178 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (-57 : ℤ) * x 7 + (-45 : ℤ) * x 19 + (48 : ℤ) * x 21 + (70 : ℤ) * x 25 + (192 : ℤ) * x 26 + (317 : ℤ) * x 27 + (445 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank_123 x h
  have r6 := rank5_0863 x h
  have r7 := rank5_0871 x h
  have r8 := rank_191 x h
  have r9 := rank5_1055 x h
  linear_combination 2 * r0 + 6 * r1 + 8 * r2 + 18 * r3 + 2 * r4 + 3 * r5 + 11 * r6 + 6 * r7 + 6 * r8 + 2 * r9

theorem cut5_0361 (x : Coord) (h : Valid x) : (525510 : ℤ) ≤ (-389 : ℤ) * x 0 + (-273 : ℤ) * x 1 + (-174 : ℤ) * x 2 + (-68 : ℤ) * x 3 + (-18 : ℤ) * x 7 + (30 : ℤ) * x 18 + (8 : ℤ) * x 21 + (58 : ℤ) * x 25 + (174 : ℤ) * x 26 + (273 : ℤ) * x 27 + (379 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_099 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank5_0592 x h
  have r5 := rank_142 x h
  have r6 := rank_178 x h
  linear_combination 2 * r0 + 10 * r1 + 10 * r2 + 6 * r3 + 17 * r4 + 3 * r5 + 10 * r6

theorem cut5_0362 (x : Coord) (h : Valid x) : (231267 : ℤ) ≤ (-175 : ℤ) * x 0 + (-125 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-25 : ℤ) * x 3 + (-10 : ℤ) * x 6 + (15 : ℤ) * x 7 + (-10 : ℤ) * x 21 + (30 : ℤ) * x 25 + (75 : ℤ) * x 26 + (125 : ℤ) * x 27 + (175 : ℤ) * x 28 := by
  have r0 := rank5_0158 x h
  have r1 := rank5_0173 x h
  have r2 := rank5_0214 x h
  have r3 := rank_136 x h
  have r4 := rank_142 x h
  have r5 := rank_173 x h
  have r6 := rank_175 x h
  have r7 := rank_187 x h
  linear_combination 2 * r0 + 2 * r1 + 3 * r2 + 10 * r3 + 2 * r4 + 1 * r5 + 3 * r6 + 2 * r7

theorem cut5_0363 (x : Coord) (h : Valid x) : (161584 : ℤ) ≤ (-121 : ℤ) * x 0 + (-85 : ℤ) * x 1 + (-54 : ℤ) * x 2 + (-19 : ℤ) * x 3 + (-15 : ℤ) * x 7 + (17 : ℤ) * x 12 + (9 : ℤ) * x 21 + (18 : ℤ) * x 25 + (49 : ℤ) * x 26 + (83 : ℤ) * x 27 + (118 : ℤ) * x 28 := by
  have r0 := rank5_0160 x h
  have r1 := rank5_0161 x h
  have r2 := rank5_0194 x h
  have r3 := rank5_0248 x h
  have r4 := rank_115 x h
  have r5 := rank5_0580 x h
  have r6 := rank5_0755 x h
  have r7 := rank_181 x h
  linear_combination 2 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 5 * r4 + 2 * r5 + 5 * r6 + 1 * r7

theorem cut5_0364 (x : Coord) (h : Valid x) : (160331 : ℤ) ≤ (-121 : ℤ) * x 0 + (-85 : ℤ) * x 1 + (-54 : ℤ) * x 2 + (-18 : ℤ) * x 3 + (-14 : ℤ) * x 7 + (18 : ℤ) * x 12 + (8 : ℤ) * x 21 + (18 : ℤ) * x 25 + (50 : ℤ) * x 26 + (82 : ℤ) * x 27 + (116 : ℤ) * x 28 := by
  have r0 := rank5_0160 x h
  have r1 := rank5_0161 x h
  have r2 := rank5_0248 x h
  have r3 := rank_115 x h
  have r4 := rank5_0580 x h
  have r5 := rank5_0755 x h
  have r6 := rank5_0787 x h
  have r7 := rank5_0789 x h
  linear_combination 2 * r0 + 2 * r1 + 2 * r2 + 4 * r3 + 2 * r4 + 4 * r5 + 1 * r6 + 1 * r7

theorem cut5_0365 (x : Coord) (h : Valid x) : (339871 : ℤ) ≤ (-261 : ℤ) * x 0 + (-185 : ℤ) * x 1 + (-114 : ℤ) * x 2 + (-38 : ℤ) * x 3 + (-14 : ℤ) * x 7 + (34 : ℤ) * x 12 + (12 : ℤ) * x 21 + (38 : ℤ) * x 25 + (114 : ℤ) * x 26 + (174 : ℤ) * x 27 + (240 : ℤ) * x 28 := by
  have r0 := rank5_0160 x h
  have r1 := rank5_0161 x h
  have r2 := rank5_0248 x h
  have r3 := rank_115 x h
  have r4 := rank_127 x h
  have r5 := rank5_0580 x h
  have r6 := rank5_0606 x h
  have r7 := rank5_0787 x h
  have r8 := rank5_0789 x h
  linear_combination 2 * r0 + 6 * r1 + 6 * r2 + 4 * r3 + 4 * r4 + 2 * r5 + 4 * r6 + 5 * r7 + 5 * r8

theorem cut5_0366 (x : Coord) (h : Valid x) : (90978 : ℤ) ≤ (-67 : ℤ) * x 0 + (-47 : ℤ) * x 1 + (-30 : ℤ) * x 2 + (-12 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (4 : ℤ) * x 18 + (4 : ℤ) * x 21 + (10 : ℤ) * x 25 + (30 : ℤ) * x 26 + (47 : ℤ) * x 27 + (65 : ℤ) * x 28 := by
  have r0 := rank_102 x h
  have r1 := rank5_0246 x h
  have r2 := rank_124 x h
  have r3 := rank5_0592 x h
  have r4 := rank_142 x h
  have r5 := rank_181 x h
  linear_combination 2 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 1 * r4 + 2 * r5

theorem cut5_0367 (x : Coord) (h : Valid x) : (91841 : ℤ) ≤ (-69 : ℤ) * x 0 + (-49 : ℤ) * x 1 + (-30 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (2 : ℤ) * x 7 + (-8 : ℤ) * x 16 + (6 : ℤ) * x 21 + (12 : ℤ) * x 25 + (30 : ℤ) * x 26 + (48 : ℤ) * x 27 + (68 : ℤ) * x 28 := by
  have r0 := rank5_0196 x h
  have r1 := rank5_0285 x h
  have r2 := rank5_0435 x h
  have r3 := rank5_0642 x h
  have r4 := rank5_0644 x h
  have r5 := rank_191 x h
  linear_combination 2 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 1 * r4 + 2 * r5

theorem cut5_0368 (x : Coord) (h : Valid x) : (414120 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-58 : ℤ) * x 3 + (20 : ℤ) * x 7 + (-40 : ℤ) * x 21 + (30 : ℤ) * x 24 + (53 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank5_0200 x h
  have r1 := rank5_0201 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_139 x h
  have r5 := rank_147 x h
  have r6 := rank5_0949 x h
  have r7 := rank5_0950 x h
  linear_combination 2 * r0 + 9 * r1 + 1 * r2 + 13 * r3 + 5 * r4 + 5 * r5 + 4 * r6 + 5 * r7

theorem cut5_0369 (x : Coord) (h : Valid x) : (967686 : ℤ) ≤ (-690 : ℤ) * x 0 + (-482 : ℤ) * x 1 + (-312 : ℤ) * x 2 + (-128 : ℤ) * x 3 + (-56 : ℤ) * x 7 + (-80 : ℤ) * x 21 + (60 : ℤ) * x 24 + (128 : ℤ) * x 25 + (312 : ℤ) * x 26 + (520 : ℤ) * x 27 + (728 : ℤ) * x 28 := by
  have r0 := rank5_0200 x h
  have r1 := rank5_0201 x h
  have r2 := rank_113 x h
  have r3 := rank5_0477 x h
  have r4 := rank_133 x h
  have r5 := rank_146 x h
  have r6 := rank5_0949 x h
  have r7 := rank5_0958 x h
  linear_combination 2 * r0 + 24 * r1 + 6 * r2 + 5 * r3 + 33 * r4 + 10 * r5 + 19 * r6 + 5 * r7

theorem cut5_0370 (x : Coord) (h : Valid x) : (92539 : ℤ) ≤ (-69 : ℤ) * x 0 + (-49 : ℤ) * x 1 + (-30 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (2 : ℤ) * x 7 + (-10 : ℤ) * x 16 + (4 : ℤ) * x 21 + (14 : ℤ) * x 25 + (30 : ℤ) * x 26 + (50 : ℤ) * x 27 + (68 : ℤ) * x 28 := by
  have r0 := rank5_0228 x h
  have r1 := rank5_0285 x h
  have r2 := rank5_0465 x h
  have r3 := rank5_0642 x h
  have r4 := rank5_0644 x h
  have r5 := rank_191 x h
  linear_combination 2 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 1 * r4 + 2 * r5

theorem cut5_0371 (x : Coord) (h : Valid x) : (92803 : ℤ) ≤ (-69 : ℤ) * x 0 + (-49 : ℤ) * x 1 + (-30 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (2 : ℤ) * x 7 + (-10 : ℤ) * x 16 + (2 : ℤ) * x 21 + (14 : ℤ) * x 25 + (30 : ℤ) * x 26 + (50 : ℤ) * x 27 + (70 : ℤ) * x 28 := by
  have r0 := rank5_0228 x h
  have r1 := rank5_0285 x h
  have r2 := rank5_0506 x h
  have r3 := rank5_0642 x h
  have r4 := rank5_0644 x h
  have r5 := rank_191 x h
  linear_combination 2 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 1 * r4 + 2 * r5

theorem cut5_0372 (x : Coord) (h : Valid x) : (92455 : ℤ) ≤ (-67 : ℤ) * x 0 + (-47 : ℤ) * x 1 + (-28 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (-8 : ℤ) * x 16 + (2 : ℤ) * x 21 + (14 : ℤ) * x 25 + (30 : ℤ) * x 26 + (50 : ℤ) * x 27 + (70 : ℤ) * x 28 := by
  have r0 := rank5_0229 x h
  have r1 := rank5_0285 x h
  have r2 := rank5_0507 x h
  have r3 := rank5_0642 x h
  have r4 := rank5_0644 x h
  have r5 := rank_191 x h
  linear_combination 2 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 1 * r4 + 2 * r5

theorem cut5_0373 (x : Coord) (h : Valid x) : (92717 : ℤ) ≤ (-67 : ℤ) * x 0 + (-47 : ℤ) * x 1 + (-30 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (-8 : ℤ) * x 16 + (2 : ℤ) * x 21 + (14 : ℤ) * x 25 + (30 : ℤ) * x 26 + (50 : ℤ) * x 27 + (70 : ℤ) * x 28 := by
  have r0 := rank5_0229 x h
  have r1 := rank5_0285 x h
  have r2 := rank5_0508 x h
  have r3 := rank5_0642 x h
  have r4 := rank5_0644 x h
  have r5 := rank_191 x h
  linear_combination 2 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 1 * r4 + 2 * r5

theorem cut5_0374 (x : Coord) (h : Valid x) : (238003 : ℤ) ≤ (-180 : ℤ) * x 0 + (-126 : ℤ) * x 1 + (-80 : ℤ) * x 2 + (-28 : ℤ) * x 3 + (-7 : ℤ) * x 7 + (13 : ℤ) * x 16 + (16 : ℤ) * x 21 + (26 : ℤ) * x 25 + (69 : ℤ) * x 26 + (122 : ℤ) * x 27 + (175 : ℤ) * x 28 := by
  have r0 := rank5_0025 x h
  have r1 := rank_097 x h
  have r2 := rank_102 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank_121 x h
  have r6 := rank5_0593 x h
  have r7 := rank5_0740 x h
  have r8 := rank5_0884 x h
  have r9 := rank5_0902 x h
  linear_combination 3 * r0 + 2 * r1 + 1 * r2 + 1 * r3 + 6 * r4 + 3 * r5 + 1 * r6 + 8 * r7 + 1 * r8 + 1 * r9

theorem cut5_0375 (x : Coord) (h : Valid x) : (238393 : ℤ) ≤ (-180 : ℤ) * x 0 + (-126 : ℤ) * x 1 + (-80 : ℤ) * x 2 + (-28 : ℤ) * x 3 + (-7 : ℤ) * x 7 + (13 : ℤ) * x 16 + (13 : ℤ) * x 21 + (26 : ℤ) * x 25 + (72 : ℤ) * x 26 + (122 : ℤ) * x 27 + (175 : ℤ) * x 28 := by
  have r0 := rank5_0025 x h
  have r1 := rank_097 x h
  have r2 := rank_102 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank_127 x h
  have r6 := rank5_0593 x h
  have r7 := rank5_0740 x h
  have r8 := rank5_0884 x h
  have r9 := rank5_0902 x h
  linear_combination 3 * r0 + 2 * r1 + 1 * r2 + 1 * r3 + 6 * r4 + 3 * r5 + 1 * r6 + 8 * r7 + 1 * r8 + 1 * r9

theorem cut5_0376 (x : Coord) (h : Valid x) : (276794 : ℤ) ≤ (-209 : ℤ) * x 0 + (-151 : ℤ) * x 1 + (-87 : ℤ) * x 2 + (-33 : ℤ) * x 3 + (-13 : ℤ) * x 7 + (19 : ℤ) * x 15 + (18 : ℤ) * x 21 + (29 : ℤ) * x 25 + (81 : ℤ) * x 26 + (145 : ℤ) * x 27 + (201 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank5_0146 x h
  have r3 := rank_098 x h
  have r4 := rank5_0246 x h
  have r5 := rank_120 x h
  have r6 := rank5_0625 x h
  have r7 := rank5_0729 x h
  have r8 := rank5_0881 x h
  have r9 := rank5_0898 x h
  linear_combination 3 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 6 * r4 + 6 * r5 + 2 * r6 + 6 * r7 + 3 * r8 + 1 * r9

theorem cut5_0377 (x : Coord) (h : Valid x) : (276794 : ℤ) ≤ (-209 : ℤ) * x 0 + (-145 : ℤ) * x 1 + (-87 : ℤ) * x 2 + (-33 : ℤ) * x 3 + (-19 : ℤ) * x 7 + (19 : ℤ) * x 15 + (12 : ℤ) * x 21 + (29 : ℤ) * x 25 + (87 : ℤ) * x 26 + (145 : ℤ) * x 27 + (201 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank5_0146 x h
  have r3 := rank_098 x h
  have r4 := rank5_0246 x h
  have r5 := rank_124 x h
  have r6 := rank5_0625 x h
  have r7 := rank5_0729 x h
  have r8 := rank5_0881 x h
  have r9 := rank5_0898 x h
  linear_combination 3 * r0 + 2 * r1 + 2 * r2 + 1 * r3 + 6 * r4 + 6 * r5 + 2 * r6 + 6 * r7 + 3 * r8 + 1 * r9

theorem cut5_0378 (x : Coord) (h : Valid x) : (1375852 : ℤ) ≤ (-1061 : ℤ) * x 0 + (-751 : ℤ) * x 1 + (-441 : ℤ) * x 2 + (-134 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-84 : ℤ) * x 14 + (100 : ℤ) * x 21 + (154 : ℤ) * x 25 + (441 : ℤ) * x 26 + (711 : ℤ) * x 27 + (1021 : ℤ) * x 28 := by
  have r0 := rank5_0037 x h
  have r1 := rank5_0044 x h
  have r2 := rank5_0149 x h
  have r3 := rank5_0168 x h
  have r4 := rank5_0169 x h
  have r5 := rank_100 x h
  have r6 := rank_112 x h
  have r7 := rank5_0297 x h
  have r8 := rank_127 x h
  have r9 := rank5_0448 x h
  have r10 := rank5_0677 x h
  have r11 := rank_161 x h
  have r12 := rank_180 x h
  have r13 := rank_191 x h
  have r14 := rank5_0995 x h
  have r15 := rank5_1055 x h
  linear_combination 3 * r0 + 5 * r1 + 5 * r2 + 3 * r3 + 18 * r4 + 8 * r5 + 17 * r6 + 3 * r7 + 29 * r8 + 11 * r9 + 18 * r10 + 3 * r11 + 9 * r12 + 17 * r13 + 3 * r14 + 3 * r15

theorem cut5_0379 (x : Coord) (h : Valid x) : (218098 : ℤ) ≤ (-162 : ℤ) * x 0 + (-112 : ℤ) * x 1 + (-63 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (-14 : ℤ) * x 7 + (-12 : ℤ) * x 12 + (8 : ℤ) * x 21 + (25 : ℤ) * x 25 + (74 : ℤ) * x 26 + (116 : ℤ) * x 27 + (163 : ℤ) * x 28 := by
  have r0 := rank5_0040 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0458 x h
  have r4 := rank5_0649 x h
  have r5 := rank5_0768 x h
  have r6 := rank5_0971 x h
  have r7 := rank5_1011 x h
  linear_combination 3 * r0 + 3 * r1 + 6 * r2 + 3 * r3 + 1 * r4 + 7 * r5 + 1 * r6 + 1 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
