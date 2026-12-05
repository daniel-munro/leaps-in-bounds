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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank086
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0100 (x : Coord) (h : Valid x) : (366202 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (10 : ℤ) * x 7 + (32 : ℤ) * x 21 + (15 : ℤ) * x 22 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (184 : ℤ) * x 27 + (266 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_106 x h
  have r3 := rank5_0238 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut5_0101 (x : Coord) (h : Valid x) : (369261 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (10 : ℤ) * x 7 + (-19 : ℤ) * x 21 + (22 : ℤ) * x 22 + (37 : ℤ) * x 25 + (116 : ℤ) * x 26 + (198 : ℤ) * x 27 + (280 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0182 x h
  have r2 := rank_104 x h
  have r3 := rank5_0233 x h
  have r4 := rank_136 x h
  have r5 := rank_144 x h
  have r6 := rank_148 x h
  have r7 := rank_177 x h
  have r8 := rank_181 x h
  have r9 := rank5_0893 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 1 * r5 + 3 * r6 + 5 * r7 + 3 * r8 + 1 * r9

theorem cut5_0102 (x : Coord) (h : Valid x) : (256047 : ℤ) ≤ (-190 : ℤ) * x 0 + (-132 : ℤ) * x 1 + (-76 : ℤ) * x 2 + (-25 : ℤ) * x 3 + (-12 : ℤ) * x 7 + (-19 : ℤ) * x 15 + (-3 : ℤ) * x 21 + (36 : ℤ) * x 25 + (83 : ℤ) * x 26 + (141 : ℤ) * x 27 + (197 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0226 x h
  have r4 := rank5_0260 x h
  have r5 := rank5_0278 x h
  have r6 := rank5_0477 x h
  have r7 := rank5_0501 x h
  have r8 := rank5_0609 x h
  have r9 := rank5_0730 x h
  have r10 := rank_191 x h
  linear_combination 1 * r0 + 3 * r1 + 1 * r2 + 2 * r3 + 1 * r4 + 4 * r5 + 5 * r6 + 1 * r7 + 2 * r8 + 4 * r9 + 5 * r10

theorem cut5_0103 (x : Coord) (h : Valid x) : (257607 : ℤ) ≤ (-191 : ℤ) * x 0 + (-133 : ℤ) * x 1 + (-81 : ℤ) * x 2 + (-25 : ℤ) * x 3 + (-5 : ℤ) * x 7 + (-24 : ℤ) * x 15 + (2 : ℤ) * x 21 + (36 : ℤ) * x 25 + (83 : ℤ) * x 26 + (141 : ℤ) * x 27 + (197 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0226 x h
  have r4 := rank5_0260 x h
  have r5 := rank5_0278 x h
  have r6 := rank5_0498 x h
  have r7 := rank5_0502 x h
  have r8 := rank5_0609 x h
  have r9 := rank5_0730 x h
  have r10 := rank_191 x h
  linear_combination 1 * r0 + 3 * r1 + 1 * r2 + 2 * r3 + 1 * r4 + 4 * r5 + 5 * r6 + 1 * r7 + 2 * r8 + 4 * r9 + 5 * r10

theorem cut5_0104 (x : Coord) (h : Valid x) : (258552 : ℤ) ≤ (-199 : ℤ) * x 0 + (-141 : ℤ) * x 1 + (-83 : ℤ) * x 2 + (-32 : ℤ) * x 3 + (2 : ℤ) * x 7 + (20 : ℤ) * x 13 + (-15 : ℤ) * x 21 + (29 : ℤ) * x 25 + (83 : ℤ) * x 26 + (140 : ℤ) * x 27 + (196 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank5_0235 x h
  have r4 := rank5_0243 x h
  have r5 := rank5_0472 x h
  have r6 := rank5_0488 x h
  have r7 := rank5_0702 x h
  have r8 := rank_173 x h
  have r9 := rank_181 x h
  linear_combination 1 * r0 + 3 * r1 + 3 * r2 + 1 * r3 + 2 * r4 + 3 * r5 + 7 * r6 + 4 * r7 + 2 * r8 + 3 * r9

theorem cut5_0105 (x : Coord) (h : Valid x) : (109085 : ℤ) ≤ (-87 : ℤ) * x 0 + (-61 : ℤ) * x 1 + (-35 : ℤ) * x 2 + (-9 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (7 : ℤ) * x 8 + (2 : ℤ) * x 21 + (9 : ℤ) * x 25 + (35 : ℤ) * x 26 + (58 : ℤ) * x 27 + (83 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0601 x h
  have r4 := rank5_0623 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 3 * r1 + 3 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0106 (x : Coord) (h : Valid x) : (329028 : ℤ) ≤ (-255 : ℤ) * x 0 + (-181 : ℤ) * x 1 + (-107 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (32 : ℤ) * x 13 + (7 : ℤ) * x 21 + (33 : ℤ) * x 25 + (107 : ℤ) * x 26 + (168 : ℤ) * x 27 + (240 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank5_0235 x h
  have r4 := rank5_0244 x h
  have r5 := rank5_0271 x h
  have r6 := rank5_0425 x h
  have r7 := rank5_0445 x h
  have r8 := rank5_0574 x h
  have r9 := rank5_0668 x h
  have r10 := rank5_0669 x h
  have r11 := rank_178 x h
  have r12 := rank_181 x h
  linear_combination 1 * r0 + 3 * r1 + 5 * r2 + 1 * r3 + 2 * r4 + 2 * r5 + 9 * r6 + 1 * r7 + 2 * r8 + 2 * r9 + 2 * r10 + 2 * r11 + 5 * r12

theorem cut5_0107 (x : Coord) (h : Valid x) : (147211 : ℤ) ≤ (-115 : ℤ) * x 0 + (-81 : ℤ) * x 1 + (-47 : ℤ) * x 2 + (-13 : ℤ) * x 3 + (9 : ℤ) * x 7 + (-10 : ℤ) * x 17 + (-5 : ℤ) * x 21 + (19 : ℤ) * x 25 + (47 : ℤ) * x 26 + (81 : ℤ) * x 27 + (115 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_100 x h
  have r2 := rank5_0213 x h
  have r3 := rank5_0299 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank5_0690 x h
  have r7 := rank5_0697 x h
  have r8 := rank_195 x h
  have r9 := rank_196 x h
  linear_combination 1 * r0 + 3 * r1 + 1 * r2 + 1 * r3 + 4 * r4 + 2 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 2 * r9

theorem cut5_0108 (x : Coord) (h : Valid x) : (410112 : ℤ) ≤ (-315 : ℤ) * x 0 + (-225 : ℤ) * x 1 + (-135 : ℤ) * x 2 + (-45 : ℤ) * x 3 + (-25 : ℤ) * x 7 + (38 : ℤ) * x 9 + (25 : ℤ) * x 21 + (45 : ℤ) * x 25 + (135 : ℤ) * x 26 + (206 : ℤ) * x 27 + (296 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0136 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_165 x h
  linear_combination 1 * r0 + 4 * r1 + 6 * r2 + 15 * r3 + 19 * r4

theorem cut5_0109 (x : Coord) (h : Valid x) : (144723 : ℤ) ≤ (-115 : ℤ) * x 0 + (-81 : ℤ) * x 1 + (-47 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (4 : ℤ) * x 4 + (9 : ℤ) * x 7 + (-1 : ℤ) * x 21 + (13 : ℤ) * x 25 + (47 : ℤ) * x 26 + (77 : ℤ) * x 27 + (111 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_139 x h
  have r5 := rank_147 x h
  have r6 := rank_173 x h
  have r7 := rank_174 x h
  linear_combination 1 * r0 + 4 * r1 + 1 * r2 + 4 * r3 + 2 * r4 + 2 * r5 + 1 * r6 + 2 * r7

theorem cut5_0110 (x : Coord) (h : Valid x) : (145775 : ℤ) ≤ (-115 : ℤ) * x 0 + (-81 : ℤ) * x 1 + (-47 : ℤ) * x 2 + (-13 : ℤ) * x 3 + (9 : ℤ) * x 7 + (-9 : ℤ) * x 21 + (-4 : ℤ) * x 24 + (17 : ℤ) * x 25 + (47 : ℤ) * x 26 + (81 : ℤ) * x 27 + (115 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_138 x h
  have r5 := rank_154 x h
  have r6 := rank_173 x h
  have r7 := rank_185 x h
  linear_combination 1 * r0 + 4 * r1 + 1 * r2 + 4 * r3 + 2 * r4 + 2 * r5 + 1 * r6 + 2 * r7

theorem cut5_0111 (x : Coord) (h : Valid x) : (145775 : ℤ) ≤ (-115 : ℤ) * x 0 + (-81 : ℤ) * x 1 + (-47 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (4 : ℤ) * x 4 + (9 : ℤ) * x 7 + (-9 : ℤ) * x 21 + (13 : ℤ) * x 25 + (47 : ℤ) * x 26 + (81 : ℤ) * x 27 + (115 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_139 x h
  have r5 := rank_147 x h
  have r6 := rank_173 x h
  have r7 := rank_174 x h
  linear_combination 1 * r0 + 4 * r1 + 1 * r2 + 4 * r3 + 2 * r4 + 2 * r5 + 1 * r6 + 2 * r7

theorem cut5_0112 (x : Coord) (h : Valid x) : (362034 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (4 : ℤ) * x 4 + (19 : ℤ) * x 7 + (28 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_146 x h
  have r6 := rank_174 x h
  have r7 := rank_176 x h
  linear_combination 1 * r0 + 5 * r1 + 5 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 4 * r6 + 5 * r7

theorem cut5_0113 (x : Coord) (h : Valid x) : (1046064 : ℤ) ≤ (-749 : ℤ) * x 0 + (-521 : ℤ) * x 1 + (-338 : ℤ) * x 2 + (-110 : ℤ) * x 3 + (-47 : ℤ) * x 6 + (-50 : ℤ) * x 7 + (-40 : ℤ) * x 21 + (157 : ℤ) * x 25 + (338 : ℤ) * x 26 + (566 : ℤ) * x 27 + (794 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0158 x h
  have r2 := rank_102 x h
  have r3 := rank_111 x h
  have r4 := rank5_0224 x h
  have r5 := rank_133 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_191 x h
  linear_combination 1 * r0 + 5 * r1 + 7 * r2 + 15 * r3 + 5 * r4 + 45 * r5 + 5 * r6 + 4 * r7 + 27 * r8

theorem cut5_0114 (x : Coord) (h : Valid x) : (1034152 : ℤ) ≤ (-794 : ℤ) * x 0 + (-566 : ℤ) * x 1 + (-338 : ℤ) * x 2 + (-110 : ℤ) * x 3 + (-47 : ℤ) * x 6 + (67 : ℤ) * x 7 + (50 : ℤ) * x 21 + (130 : ℤ) * x 25 + (338 : ℤ) * x 26 + (521 : ℤ) * x 27 + (749 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0173 x h
  have r3 := rank5_0214 x h
  have r4 := rank_127 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  have r8 := rank_187 x h
  linear_combination 1 * r0 + 5 * r1 + 12 * r2 + 15 * r3 + 45 * r4 + 5 * r5 + 4 * r6 + 22 * r7 + 5 * r8

theorem cut5_0115 (x : Coord) (h : Valid x) : (405039 : ℤ) ≤ (-318 : ℤ) * x 0 + (-226 : ℤ) * x 1 + (-134 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (1 : ℤ) * x 7 + (32 : ℤ) * x 12 + (9 : ℤ) * x 21 + (42 : ℤ) * x 25 + (134 : ℤ) * x 26 + (212 : ℤ) * x 27 + (290 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0160 x h
  have r2 := rank5_0161 x h
  have r3 := rank5_0248 x h
  have r4 := rank_115 x h
  have r5 := rank_127 x h
  have r6 := rank5_0580 x h
  have r7 := rank_148 x h
  have r8 := rank5_0822 x h
  linear_combination 1 * r0 + 5 * r1 + 5 * r2 + 5 * r3 + 3 * r4 + 9 * r5 + 5 * r6 + 4 * r7 + 9 * r8

theorem cut5_0116 (x : Coord) (h : Valid x) : (258165 : ℤ) ≤ (-199 : ℤ) * x 0 + (-141 : ℤ) * x 1 + (-83 : ℤ) * x 2 + (-32 : ℤ) * x 3 + (5 : ℤ) * x 7 + (17 : ℤ) * x 13 + (-15 : ℤ) * x 21 + (29 : ℤ) * x 25 + (83 : ℤ) * x 26 + (140 : ℤ) * x 27 + (196 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0235 x h
  have r3 := rank5_0243 x h
  have r4 := rank5_0488 x h
  have r5 := rank5_0702 x h
  have r6 := rank_173 x h
  have r7 := rank_176 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 2 * r3 + 10 * r4 + 4 * r5 + 2 * r6 + 3 * r7

theorem cut5_0117 (x : Coord) (h : Valid x) : (256343 : ℤ) ≤ (-199 : ℤ) * x 0 + (-141 : ℤ) * x 1 + (-83 : ℤ) * x 2 + (-30 : ℤ) * x 3 + (15 : ℤ) * x 7 + (5 : ℤ) * x 13 + (-15 : ℤ) * x 21 + (29 : ℤ) * x 25 + (83 : ℤ) * x 26 + (140 : ℤ) * x 27 + (196 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0235 x h
  have r3 := rank5_0246 x h
  have r4 := rank_136 x h
  have r5 := rank5_0702 x h
  have r6 := rank_173 x h
  have r7 := rank_176 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 2 * r3 + 10 * r4 + 4 * r5 + 4 * r6 + 1 * r7

theorem cut5_0118 (x : Coord) (h : Valid x) : (296207 : ℤ) ≤ (-234 : ℤ) * x 0 + (-166 : ℤ) * x 1 + (-98 : ℤ) * x 2 + (-30 : ℤ) * x 3 + (5 : ℤ) * x 6 + (12 : ℤ) * x 7 + (18 : ℤ) * x 21 + (30 : ℤ) * x 25 + (88 : ℤ) * x 26 + (156 : ℤ) * x 27 + (219 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0246 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 7 * r1 + 5 * r2 + 10 * r3 + 4 * r4 + 7 * r5

theorem cut5_0119 (x : Coord) (h : Valid x) : (124660 : ℤ) ≤ (-101 : ℤ) * x 0 + (-71 : ℤ) * x 1 + (-41 : ℤ) * x 2 + (-15 : ℤ) * x 3 + (14 : ℤ) * x 6 + (1 : ℤ) * x 7 + (3 : ℤ) * x 21 + (15 : ℤ) * x 25 + (41 : ℤ) * x 26 + (62 : ℤ) * x 27 + (92 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0238 x h
  have r2 := rank_127 x h
  have r3 := rank_158 x h
  have r4 := rank_173 x h
  linear_combination 1 * r0 + 7 * r1 + 2 * r2 + 4 * r3 + 1 * r4


end LeapsInBounds.Proofs.Golomb586Case5Direct
