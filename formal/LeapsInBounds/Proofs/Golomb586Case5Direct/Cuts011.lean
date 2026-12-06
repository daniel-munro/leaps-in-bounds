/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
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

theorem cut5_0220 (x : Coord) (h : Valid x) : (82449 : ℤ) ≤ (-63 : ℤ) * x 0 + (-45 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (3 : ℤ) * x 7 + (6 : ℤ) * x 21 + (2 : ℤ) * x 24 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (42 : ℤ) * x 27 + (59 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_102 x h
  have r2 := rank5_0246 x h
  have r3 := rank_121 x h
  have r4 := rank_146 x h
  have r5 := rank_176 x h
  have r6 := rank5_0949 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 1 * r5 + 1 * r6

theorem cut5_0221 (x : Coord) (h : Valid x) : (36179 : ℤ) ≤ (-28 : ℤ) * x 0 + (-20 : ℤ) * x 1 + (-12 : ℤ) * x 2 + (-5 : ℤ) * x 3 + (3 : ℤ) * x 7 + (1 : ℤ) * x 20 + (4 : ℤ) * x 25 + (12 : ℤ) * x 26 + (19 : ℤ) * x 27 + (26 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_127 x h
  have r2 := rank5_0459 x h
  have r3 := rank_173 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3

theorem cut5_0222 (x : Coord) (h : Valid x) : (36179 : ℤ) ≤ (-28 : ℤ) * x 0 + (-20 : ℤ) * x 1 + (-12 : ℤ) * x 2 + (-4 : ℤ) * x 3 + (3 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (5 : ℤ) * x 25 + (12 : ℤ) * x 26 + (19 : ℤ) * x 27 + (26 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_127 x h
  have r2 := rank5_0466 x h
  have r3 := rank_173 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3

theorem cut5_0223 (x : Coord) (h : Valid x) : (36575 : ℤ) ≤ (-28 : ℤ) * x 0 + (-20 : ℤ) * x 1 + (-12 : ℤ) * x 2 + (-5 : ℤ) * x 3 + (3 : ℤ) * x 7 + (1 : ℤ) * x 20 + (-3 : ℤ) * x 21 + (4 : ℤ) * x 25 + (12 : ℤ) * x 26 + (20 : ℤ) * x 27 + (28 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_136 x h
  have r2 := rank5_0484 x h
  have r3 := rank_173 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3

theorem cut5_0224 (x : Coord) (h : Valid x) : (36575 : ℤ) ≤ (-28 : ℤ) * x 0 + (-20 : ℤ) * x 1 + (-12 : ℤ) * x 2 + (-4 : ℤ) * x 3 + (3 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (-3 : ℤ) * x 21 + (5 : ℤ) * x 25 + (12 : ℤ) * x 26 + (20 : ℤ) * x 27 + (28 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_136 x h
  have r2 := rank5_0527 x h
  have r3 := rank_173 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3

theorem cut5_0225 (x : Coord) (h : Valid x) : (184070 : ℤ) ≤ (-133 : ℤ) * x 0 + (-93 : ℤ) * x 1 + (-59 : ℤ) * x 2 + (-20 : ℤ) * x 3 + (-15 : ℤ) * x 7 + (-16 : ℤ) * x 19 + (18 : ℤ) * x 21 + (20 : ℤ) * x 25 + (60 : ℤ) * x 26 + (100 : ℤ) * x 27 + (138 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0821 x h
  have r6 := rank_171 x h
  have r7 := rank5_0867 x h
  have r8 := rank5_0875 x h
  have r9 := rank5_1039 x h
  linear_combination 1 * r0 + 2 * r1 + 2 * r2 + 6 * r3 + 1 * r4 + 1 * r5 + 3 * r6 + 1 * r7 + 2 * r8 + 1 * r9

theorem cut5_0226 (x : Coord) (h : Valid x) : (342604 : ℤ) ≤ (-259 : ℤ) * x 0 + (-185 : ℤ) * x 1 + (-111 : ℤ) * x 2 + (-39 : ℤ) * x 3 + (-24 : ℤ) * x 4 + (29 : ℤ) * x 7 + (13 : ℤ) * x 21 + (49 : ℤ) * x 25 + (111 : ℤ) * x 26 + (171 : ℤ) * x 27 + (245 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0172 x h
  have r2 := rank5_0192 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank5_0443 x h
  have r6 := rank_154 x h
  have r7 := rank_194 x h
  have r8 := rank5_0921 x h
  linear_combination 1 * r0 + 2 * r1 + 5 * r2 + 3 * r3 + 9 * r4 + 5 * r5 + 5 * r6 + 5 * r7 + 2 * r8

theorem cut5_0227 (x : Coord) (h : Valid x) : (343929 : ℤ) ≤ (-259 : ℤ) * x 0 + (-185 : ℤ) * x 1 + (-111 : ℤ) * x 2 + (-39 : ℤ) * x 3 + (-24 : ℤ) * x 4 + (29 : ℤ) * x 7 + (3 : ℤ) * x 21 + (49 : ℤ) * x 25 + (111 : ℤ) * x 26 + (176 : ℤ) * x 27 + (250 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0172 x h
  have r2 := rank5_0192 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_138 x h
  have r6 := rank_154 x h
  have r7 := rank_194 x h
  have r8 := rank5_0921 x h
  linear_combination 1 * r0 + 2 * r1 + 5 * r2 + 3 * r3 + 9 * r4 + 5 * r5 + 5 * r6 + 5 * r7 + 2 * r8

theorem cut5_0228 (x : Coord) (h : Valid x) : (477096 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (15 : ℤ) * x 7 + (17 : ℤ) * x 18 + (18 : ℤ) * x 21 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_142 x h
  have r6 := rank_178 x h
  have r7 := rank_181 x h
  linear_combination 1 * r0 + 5 * r1 + 7 * r2 + 3 * r3 + 19 * r4 + 5 * r5 + 5 * r6 + 7 * r7

theorem cut5_0229 (x : Coord) (h : Valid x) : (477096 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (-18 : ℤ) * x 7 + (-17 : ℤ) * x 10 + (-15 : ℤ) * x 21 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_142 x h
  have r6 := rank_187 x h
  have r7 := rank_191 x h
  linear_combination 1 * r0 + 5 * r1 + 7 * r2 + 3 * r3 + 19 * r4 + 5 * r5 + 5 * r6 + 7 * r7

theorem cut5_0230 (x : Coord) (h : Valid x) : (471923 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (-42 : ℤ) * x 7 + (-17 : ℤ) * x 10 + (23 : ℤ) * x 21 + (69 : ℤ) * x 25 + (156 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0223 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_142 x h
  have r6 := rank_191 x h
  linear_combination 1 * r0 + 7 * r1 + 5 * r2 + 3 * r3 + 19 * r4 + 5 * r5 + 12 * r6

theorem cut5_0231 (x : Coord) (h : Valid x) : (474355 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (-42 : ℤ) * x 7 + (-17 : ℤ) * x 10 + (4 : ℤ) * x 21 + (69 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0223 x h
  have r3 := rank_113 x h
  have r4 := rank5_0458 x h
  have r5 := rank_142 x h
  have r6 := rank_191 x h
  linear_combination 1 * r0 + 7 * r1 + 5 * r2 + 3 * r3 + 19 * r4 + 5 * r5 + 12 * r6

theorem cut5_0232 (x : Coord) (h : Valid x) : (476806 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (-42 : ℤ) * x 7 + (-17 : ℤ) * x 10 + (-15 : ℤ) * x 21 + (69 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0223 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_142 x h
  have r6 := rank_191 x h
  linear_combination 1 * r0 + 7 * r1 + 5 * r2 + 3 * r3 + 19 * r4 + 5 * r5 + 12 * r6

theorem cut5_0233 (x : Coord) (h : Valid x) : (443327 : ℤ) ≤ (-336 : ℤ) * x 0 + (-240 : ℤ) * x 1 + (-144 : ℤ) * x 2 + (-55 : ℤ) * x 3 + (-15 : ℤ) * x 4 + (20 : ℤ) * x 7 + (40 : ℤ) * x 21 + (58 : ℤ) * x 25 + (128 : ℤ) * x 26 + (224 : ℤ) * x 27 + (320 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank5_0285 x h
  have r4 := rank_121 x h
  have r5 := rank5_0631 x h
  have r6 := rank_144 x h
  have r7 := rank5_0913 x h
  have r8 := rank_194 x h
  have r9 := rank5_0921 x h
  have r10 := rank5_1055 x h
  linear_combination 1 * r0 + 11 * r1 + 3 * r2 + 1 * r3 + 16 * r4 + 1 * r5 + 4 * r6 + 1 * r7 + 2 * r8 + 7 * r9 + 1 * r10

theorem cut5_0234 (x : Coord) (h : Valid x) : (475396 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (-47 : ℤ) * x 7 + (11 : ℤ) * x 21 + (17 : ℤ) * x 24 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0438 x h
  have r4 := rank_123 x h
  have r5 := rank_146 x h
  have r6 := rank5_0949 x h
  have r7 := rank5_0957 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 5 * r3 + 14 * r4 + 5 * r5 + 7 * r6 + 5 * r7

theorem cut5_0235 (x : Coord) (h : Valid x) : (477188 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-137 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (-47 : ℤ) * x 7 + (-3 : ℤ) * x 21 + (17 : ℤ) * x 24 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (255 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank5_0438 x h
  have r4 := rank5_0458 x h
  have r5 := rank_146 x h
  have r6 := rank5_0949 x h
  have r7 := rank5_0957 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 5 * r3 + 14 * r4 + 5 * r5 + 7 * r6 + 5 * r7

theorem cut5_0236 (x : Coord) (h : Valid x) : (474016 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (-23 : ℤ) * x 7 + (17 : ℤ) * x 18 + (-27 : ℤ) * x 21 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_142 x h
  have r5 := rank_177 x h
  have r6 := rank_178 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 7 * r5 + 5 * r6

theorem cut5_0237 (x : Coord) (h : Valid x) : (479013 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-57 : ℤ) * x 3 + (15 : ℤ) * x 7 + (17 : ℤ) * x 18 + (-27 : ℤ) * x 21 + (52 : ℤ) * x 25 + (156 : ℤ) * x 26 + (260 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_142 x h
  have r5 := rank_177 x h
  have r6 := rank_178 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 19 * r3 + 5 * r4 + 7 * r5 + 5 * r6

theorem cut5_0238 (x : Coord) (h : Valid x) : (475019 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-39 : ℤ) * x 15 + (42 : ℤ) * x 21 + (60 : ℤ) * x 25 + (156 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank5_0261 x h
  have r3 := rank5_0450 x h
  have r4 := rank5_0451 x h
  have r5 := rank_142 x h
  have r6 := rank_175 x h
  have r7 := rank_187 x h
  have r8 := rank_191 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 17 * r3 + 2 * r4 + 5 * r5 + 4 * r6 + 5 * r7 + 3 * r8

theorem cut5_0239 (x : Coord) (h : Valid x) : (475283 : ℤ) ≤ (-364 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (27 : ℤ) * x 7 + (-39 : ℤ) * x 15 + (40 : ℤ) * x 21 + (60 : ℤ) * x 25 + (156 : ℤ) * x 26 + (243 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank5_0261 x h
  have r3 := rank5_0450 x h
  have r4 := rank5_0464 x h
  have r5 := rank_142 x h
  have r6 := rank_175 x h
  have r7 := rank_187 x h
  have r8 := rank_191 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 17 * r3 + 2 * r4 + 5 * r5 + 4 * r6 + 5 * r7 + 3 * r8


end LeapsInBounds.Proofs.Golomb586Case5Direct
