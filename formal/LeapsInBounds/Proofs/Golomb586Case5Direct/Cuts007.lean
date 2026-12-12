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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0140 (x : Coord) (h : Valid x) : (362225 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-4 : ℤ) * x 19 + (9 : ℤ) * x 21 + (41 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0141 (x : Coord) (h : Valid x) : (363427 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-14 : ℤ) * x 15 + (23 : ℤ) * x 21 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0451 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0142 (x : Coord) (h : Valid x) : (364770 : ℤ) ≤ (-269 : ℤ) * x 0 + (-187 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (-9 : ℤ) * x 7 + (-9 : ℤ) * x 11 + (-19 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_148 x h
  have r5 := rank_189 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0143 (x : Coord) (h : Valid x) : (368452 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (19 : ℤ) * x 7 + (9 : ℤ) * x 17 + (-19 : ℤ) * x 21 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_148 x h
  have r5 := rank_176 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0144 (x : Coord) (h : Valid x) : (366859 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 18 + (-19 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_148 x h
  have r5 := rank_185 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0145 (x : Coord) (h : Valid x) : (368452 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-9 : ℤ) * x 11 + (-19 : ℤ) * x 21 + (46 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_148 x h
  have r5 := rank_189 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0146 (x : Coord) (h : Valid x) : (365907 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (19 : ℤ) * x 7 + (4 : ℤ) * x 9 + (-19 : ℤ) * x 21 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0147 (x : Coord) (h : Valid x) : (365907 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-4 : ℤ) * x 19 + (-19 : ℤ) * x 21 + (41 : ℤ) * x 25 + (119 : ℤ) * x 26 + (201 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_157 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0148 (x : Coord) (h : Valid x) : (356959 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (16 : ℤ) * x 7 + (12 : ℤ) * x 12 + (23 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (260 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_115 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank5_0822 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0149 (x : Coord) (h : Valid x) : (358779 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (16 : ℤ) * x 7 + (12 : ℤ) * x 12 + (9 : ℤ) * x 21 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (260 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_115 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank5_0822 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0150 (x : Coord) (h : Valid x) : (360100 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-3 : ℤ) * x 16 + (26 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0151 (x : Coord) (h : Valid x) : (360613 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (9 : ℤ) * x 7 + (10 : ℤ) * x 11 + (23 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0152 (x : Coord) (h : Valid x) : (360613 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-10 : ℤ) * x 17 + (33 : ℤ) * x 21 + (37 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0153 (x : Coord) (h : Valid x) : (362433 : ℤ) ≤ (-283 : ℤ) * x 0 + (-201 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (19 : ℤ) * x 7 + (-10 : ℤ) * x 17 + (19 : ℤ) * x 21 + (37 : ℤ) * x 25 + (119 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 10 * r1 + 3 * r2 + 14 * r3 + 4 * r4 + 9 * r5

theorem cut5_0154 (x : Coord) (h : Valid x) : (834097 : ℤ) ≤ (-686 : ℤ) * x 0 + (-474 : ℤ) * x 1 + (-262 : ℤ) * x 2 + (-65 : ℤ) * x 3 + (54 : ℤ) * x 7 + (49 : ℤ) * x 21 + (-56 : ℤ) * x 24 + (78 : ℤ) * x 25 + (262 : ℤ) * x 26 + (444 : ℤ) * x 27 + (656 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_095 x h
  have r2 := rank_097 x h
  have r3 := rank5_0172 x h
  have r4 := rank_113 x h
  have r5 := rank_127 x h
  have r6 := rank5_0443 x h
  have r7 := rank_154 x h
  have r8 := rank5_0921 x h
  linear_combination 1 * r0 + 13 * r1 + 8 * r2 + 15 * r3 + 11 * r4 + 17 * r5 + 13 * r6 + 13 * r7 + 15 * r8

theorem cut5_0155 (x : Coord) (h : Valid x) : (837542 : ℤ) ≤ (-686 : ℤ) * x 0 + (-474 : ℤ) * x 1 + (-262 : ℤ) * x 2 + (-65 : ℤ) * x 3 + (54 : ℤ) * x 7 + (23 : ℤ) * x 21 + (-56 : ℤ) * x 24 + (78 : ℤ) * x 25 + (262 : ℤ) * x 26 + (457 : ℤ) * x 27 + (669 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_095 x h
  have r2 := rank_097 x h
  have r3 := rank5_0172 x h
  have r4 := rank_113 x h
  have r5 := rank_127 x h
  have r6 := rank_138 x h
  have r7 := rank_154 x h
  have r8 := rank5_0921 x h
  linear_combination 1 * r0 + 13 * r1 + 8 * r2 + 15 * r3 + 11 * r4 + 17 * r5 + 13 * r6 + 13 * r7 + 15 * r8

theorem cut5_0156 (x : Coord) (h : Valid x) : (649738 : ℤ) ≤ (-507 : ℤ) * x 0 + (-361 : ℤ) * x 1 + (-215 : ℤ) * x 2 + (-83 : ℤ) * x 3 + (36 : ℤ) * x 7 + (26 : ℤ) * x 13 + (14 : ℤ) * x 21 + (73 : ℤ) * x 25 + (215 : ℤ) * x 26 + (334 : ℤ) * x 27 + (468 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0271 x h
  have r4 := rank5_0422 x h
  have r5 := rank_127 x h
  have r6 := rank5_0574 x h
  have r7 := rank5_0605 x h
  have r8 := rank5_0702 x h
  have r9 := rank5_0818 x h
  have r10 := rank_174 x h
  have r11 := rank_181 x h
  linear_combination 1 * r0 + 17 * r1 + 4 * r2 + 2 * r3 + 10 * r4 + 15 * r5 + 2 * r6 + 3 * r7 + 4 * r8 + 5 * r9 + 5 * r10 + 5 * r11

theorem cut5_0157 (x : Coord) (h : Valid x) : (231453 : ℤ) ≤ (-179 : ℤ) * x 0 + (-127 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-27 : ℤ) * x 3 + (16 : ℤ) * x 7 + (-16 : ℤ) * x 21 + (1 : ℤ) * x 23 + (26 : ℤ) * x 25 + (75 : ℤ) * x 26 + (127 : ℤ) * x 27 + (179 : ℤ) * x 28 := by
  have r0 := rank5_0073 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 1 * r0 + 6 * r1 + 1 * r2 + 10 * r3 + 3 * r4 + 5 * r5

theorem cut5_0158 (x : Coord) (h : Valid x) : (1299549 : ℤ) ≤ (-997 : ℤ) * x 0 + (-709 : ℤ) * x 1 + (-421 : ℤ) * x 2 + (-133 : ℤ) * x 3 + (33 : ℤ) * x 7 + (-69 : ℤ) * x 21 + (55 : ℤ) * x 22 + (134 : ℤ) * x 25 + (421 : ℤ) * x 26 + (699 : ℤ) * x 27 + (987 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_094 x h
  have r2 := rank5_0109 x h
  have r3 := rank5_0182 x h
  have r4 := rank_104 x h
  have r5 := rank5_0238 x h
  have r6 := rank_136 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 32 * r4 + 10 * r5 + 50 * r6 + 3 * r7 + 11 * r8 + 32 * r9

theorem cut5_0159 (x : Coord) (h : Valid x) : (802739 : ℤ) ≤ (-588 : ℤ) * x 0 + (-408 : ℤ) * x 1 + (-228 : ℤ) * x 2 + (-83 : ℤ) * x 3 + (-32 : ℤ) * x 6 + (-77 : ℤ) * x 7 + (39 : ℤ) * x 21 + (118 : ℤ) * x 25 + (263 : ℤ) * x 26 + (408 : ℤ) * x 27 + (588 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_101 x h
  have r4 := rank_102 x h
  have r5 := rank_111 x h
  have r6 := rank_123 x h
  have r7 := rank_148 x h
  have r8 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 6 * r4 + 13 * r5 + 35 * r6 + 7 * r7 + 21 * r8


end LeapsInBounds.Proofs.Golomb586Case5Direct
