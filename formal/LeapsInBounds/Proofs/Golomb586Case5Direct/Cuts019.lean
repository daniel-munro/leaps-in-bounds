/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank085
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank121
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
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

theorem cut5_0380 (x : Coord) (h : Valid x) : (218485 : ℤ) ≤ (-162 : ℤ) * x 0 + (-112 : ℤ) * x 1 + (-63 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (-14 : ℤ) * x 7 + (-12 : ℤ) * x 12 + (5 : ℤ) * x 21 + (25 : ℤ) * x 25 + (74 : ℤ) * x 26 + (116 : ℤ) * x 27 + (166 : ℤ) * x 28 := by
  have r0 := rank5_0040 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0483 x h
  have r4 := rank5_0649 x h
  have r5 := rank5_0768 x h
  have r6 := rank5_0971 x h
  have r7 := rank5_1011 x h
  linear_combination 3 * r0 + 3 * r1 + 6 * r2 + 3 * r3 + 1 * r4 + 7 * r5 + 1 * r6 + 1 * r7

theorem cut5_0381 (x : Coord) (h : Valid x) : (218875 : ℤ) ≤ (-162 : ℤ) * x 0 + (-112 : ℤ) * x 1 + (-66 : ℤ) * x 2 + (-23 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (-12 : ℤ) * x 12 + (5 : ℤ) * x 21 + (25 : ℤ) * x 25 + (74 : ℤ) * x 26 + (116 : ℤ) * x 27 + (166 : ℤ) * x 28 := by
  have r0 := rank5_0040 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank5_0649 x h
  have r5 := rank5_0768 x h
  have r6 := rank5_0971 x h
  have r7 := rank5_1011 x h
  linear_combination 3 * r0 + 3 * r1 + 6 * r2 + 3 * r3 + 1 * r4 + 7 * r5 + 1 * r6 + 1 * r7

theorem cut5_0382 (x : Coord) (h : Valid x) : (277181 : ℤ) ≤ (-208 : ℤ) * x 0 + (-146 : ℤ) * x 1 + (-90 : ℤ) * x 2 + (-31 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (-15 : ℤ) * x 12 + (29 : ℤ) * x 21 + (31 : ℤ) * x 25 + (87 : ℤ) * x 26 + (141 : ℤ) * x 27 + (203 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank_121 x h
  have r5 := rank5_0744 x h
  have r6 := rank5_0768 x h
  have r7 := rank5_0773 x h
  have r8 := rank5_0774 x h
  have r9 := rank5_0866 x h
  linear_combination 3 * r0 + 1 * r1 + 3 * r2 + 7 * r3 + 5 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 6 * r8 + 3 * r9

theorem cut5_0383 (x : Coord) (h : Valid x) : (277831 : ℤ) ≤ (-208 : ℤ) * x 0 + (-146 : ℤ) * x 1 + (-90 : ℤ) * x 2 + (-31 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (-15 : ℤ) * x 12 + (24 : ℤ) * x 21 + (31 : ℤ) * x 25 + (92 : ℤ) * x 26 + (141 : ℤ) * x 27 + (203 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank_127 x h
  have r5 := rank5_0744 x h
  have r6 := rank5_0768 x h
  have r7 := rank5_0773 x h
  have r8 := rank5_0774 x h
  have r9 := rank5_0866 x h
  linear_combination 3 * r0 + 1 * r1 + 3 * r2 + 7 * r3 + 5 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 6 * r8 + 3 * r9

theorem cut5_0384 (x : Coord) (h : Valid x) : (345386 : ℤ) ≤ (-262 : ℤ) * x 0 + (-191 : ℤ) * x 1 + (-111 : ℤ) * x 2 + (-36 : ℤ) * x 3 + (9 : ℤ) * x 4 + (-14 : ℤ) * x 7 + (32 : ℤ) * x 21 + (31 : ℤ) * x 25 + (102 : ℤ) * x 26 + (182 : ℤ) * x 27 + (258 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank5_0329 x h
  have r6 := rank_120 x h
  have r7 := rank5_0622 x h
  have r8 := rank_146 x h
  have r9 := rank_180 x h
  have r10 := rank_181 x h
  have r11 := rank5_0893 x h
  have r12 := rank5_1055 x h
  linear_combination 3 * r0 + 2 * r1 + 6 * r2 + 2 * r3 + 3 * r4 + 2 * r5 + 9 * r6 + 2 * r7 + 3 * r8 + 1 * r9 + 3 * r10 + 2 * r11 + 2 * r12

theorem cut5_0385 (x : Coord) (h : Valid x) : (827386 : ℤ) ≤ (-621 : ℤ) * x 0 + (-435 : ℤ) * x 1 + (-270 : ℤ) * x 2 + (-103 : ℤ) * x 3 + (-46 : ℤ) * x 7 + (40 : ℤ) * x 13 + (73 : ℤ) * x 21 + (84 : ℤ) * x 25 + (249 : ℤ) * x 26 + (428 : ℤ) * x 27 + (601 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_101 x h
  have r2 := rank5_0178 x h
  have r3 := rank5_0246 x h
  have r4 := rank5_0271 x h
  have r5 := rank5_0387 x h
  have r6 := rank5_0445 x h
  have r7 := rank5_0618 x h
  have r8 := rank5_0679 x h
  have r9 := rank_165 x h
  have r10 := rank_181 x h
  linear_combination 3 * r0 + 17 * r1 + 2 * r2 + 11 * r3 + 2 * r4 + 21 * r5 + 6 * r6 + 2 * r7 + 9 * r8 + 1 * r9 + 19 * r10

theorem cut5_0386 (x : Coord) (h : Valid x) : (291906 : ℤ) ≤ (-224 : ℤ) * x 0 + (-156 : ℤ) * x 1 + (-93 : ℤ) * x 2 + (-29 : ℤ) * x 3 + (7 : ℤ) * x 7 + (-23 : ℤ) * x 20 + (-4 : ℤ) * x 21 + (39 : ℤ) * x 25 + (93 : ℤ) * x 26 + (161 : ℤ) * x 27 + (229 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank5_0327 x h
  have r4 := rank5_0527 x h
  have r5 := rank5_0651 x h
  have r6 := rank_158 x h
  have r7 := rank_185 x h
  linear_combination 3 * r0 + 3 * r1 + 4 * r2 + 5 * r3 + 5 * r4 + 5 * r5 + 4 * r6 + 5 * r7

theorem cut5_0387 (x : Coord) (h : Valid x) : (543581 : ℤ) ≤ (-422 : ℤ) * x 0 + (-296 : ℤ) * x 1 + (-170 : ℤ) * x 2 + (-55 : ℤ) * x 3 + (45 : ℤ) * x 7 + (-45 : ℤ) * x 9 + (11 : ℤ) * x 21 + (63 : ℤ) * x 25 + (181 : ℤ) * x 26 + (281 : ℤ) * x 27 + (407 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank5_0835 x h
  have r6 := rank5_0850 x h
  have r7 := rank5_0863 x h
  linear_combination 3 * r0 + 14 * r1 + 1 * r2 + 26 * r3 + 8 * r4 + 1 * r5 + 3 * r6 + 7 * r7

theorem cut5_0388 (x : Coord) (h : Valid x) : (544792 : ℤ) ≤ (-422 : ℤ) * x 0 + (-296 : ℤ) * x 1 + (-177 : ℤ) * x 2 + (-55 : ℤ) * x 3 + (45 : ℤ) * x 7 + (-38 : ℤ) * x 9 + (11 : ℤ) * x 21 + (63 : ℤ) * x 25 + (181 : ℤ) * x 26 + (281 : ℤ) * x 27 + (407 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank5_0835 x h
  have r6 := rank5_0850 x h
  have r7 := rank_171 x h
  linear_combination 3 * r0 + 14 * r1 + 1 * r2 + 26 * r3 + 8 * r4 + 1 * r5 + 3 * r6 + 7 * r7

theorem cut5_0389 (x : Coord) (h : Valid x) : (10347869 : ℤ) ≤ (-7975 : ℤ) * x 0 + (-5655 : ℤ) * x 1 + (-3335 : ℤ) * x 2 + (-1015 : ℤ) * x 3 + (259 : ℤ) * x 7 + (-686 : ℤ) * x 18 + (715 : ℤ) * x 21 + (1321 : ℤ) * x 25 + (3335 : ℤ) * x 26 + (5358 : ℤ) * x 27 + (7678 : ℤ) * x 28 := by
  have r0 := rank5_0047 x h
  have r1 := rank5_0048 x h
  have r2 := rank_097 x h
  have r3 := rank5_0189 x h
  have r4 := rank5_0221 x h
  have r5 := rank_113 x h
  have r6 := rank5_0285 x h
  have r7 := rank5_0320 x h
  have r8 := rank_127 x h
  have r9 := rank5_0659 x h
  have r10 := rank_148 x h
  have r11 := rank_187 x h
  have r12 := rank5_1055 x h
  linear_combination 3 * r0 + 34 * r1 + 8 * r2 + 136 * r3 + 102 * r4 + 126 * r5 + 37 * r6 + 34 * r7 + 297 * r8 + 34 * r9 + 111 * r10 + 204 * r11 + 34 * r12

theorem cut5_0390 (x : Coord) (h : Valid x) : (19597836 : ℤ) ≤ (-14077 : ℤ) * x 0 + (-9707 : ℤ) * x 1 + (-5758 : ℤ) * x 2 + (-2020 : ℤ) * x 3 + (-2527 : ℤ) * x 6 + (-478 : ℤ) * x 7 + (919 : ℤ) * x 21 + (2410 : ℤ) * x 25 + (6390 : ℤ) * x 26 + (10239 : ℤ) * x 27 + (14609 : ℤ) * x 28 := by
  have r0 := rank5_0051 x h
  have r1 := rank_095 x h
  have r2 := rank5_0158 x h
  have r3 := rank5_0173 x h
  have r4 := rank5_0228 x h
  have r5 := rank5_0265 x h
  have r6 := rank5_0267 x h
  have r7 := rank5_0579 x h
  have r8 := rank5_0592 x h
  have r9 := rank_146 x h
  have r10 := rank_148 x h
  have r11 := rank5_0668 x h
  have r12 := rank5_0684 x h
  have r13 := rank5_0757 x h
  have r14 := rank_191 x h
  have r15 := rank5_1008 x h
  have r16 := rank5_1055 x h
  linear_combination 3 * r0 + 39 * r1 + 145 * r2 + 296 * r3 + 94 * r4 + 145 * r5 + 387 * r6 + 97 * r7 + 421 * r8 + 3 * r9 + 156 * r10 + 3 * r11 + 3 * r12 + 3 * r13 + 293 * r14 + 3 * r15 + 94 * r16

theorem cut5_0391 (x : Coord) (h : Valid x) : (5599555 : ℤ) ≤ (-4232 : ℤ) * x 0 + (-2978 : ℤ) * x 1 + (-1724 : ℤ) * x 2 + (-613 : ℤ) * x 3 + (232 : ℤ) * x 7 + (-525 : ℤ) * x 8 + (430 : ℤ) * x 21 + (654 : ℤ) * x 25 + (1790 : ℤ) * x 26 + (2856 : ℤ) * x 27 + (4110 : ℤ) * x 28 := by
  have r0 := rank5_0052 x h
  have r1 := rank5_0099 x h
  have r2 := rank5_0156 x h
  have r3 := rank5_0171 x h
  have r4 := rank_100 x h
  have r5 := rank5_0193 x h
  have r6 := rank5_0292 x h
  have r7 := rank5_0335 x h
  have r8 := rank_127 x h
  have r9 := rank5_0641 x h
  have r10 := rank5_0648 x h
  have r11 := rank5_0650 x h
  have r12 := rank_180 x h
  have r13 := rank5_0984 x h
  have r14 := rank5_1055 x h
  linear_combination 3 * r0 + 41 * r1 + 73 * r2 + 26 * r3 + 2 * r4 + 16 * r5 + 63 * r6 + 14 * r7 + 188 * r8 + 16 * r9 + 36 * r10 + 14 * r11 + 42 * r12 + 77 * r13 + 16 * r14

theorem cut5_0392 (x : Coord) (h : Valid x) : (331012 : ℤ) ≤ (-261 : ℤ) * x 0 + (-185 : ℤ) * x 1 + (-110 : ℤ) * x 2 + (-35 : ℤ) * x 3 + (12 : ℤ) * x 7 + (22 : ℤ) * x 16 + (7 : ℤ) * x 21 + (33 : ℤ) * x 25 + (109 : ℤ) * x 26 + (166 : ℤ) * x 27 + (242 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0593 x h
  have r5 := rank5_0673 x h
  have r6 := rank5_0767 x h
  have r7 := rank5_0778 x h
  have r8 := rank5_0902 x h
  have r9 := rank5_0903 x h
  linear_combination 3 * r0 + 7 * r1 + 4 * r2 + 11 * r3 + 1 * r4 + 3 * r5 + 4 * r6 + 3 * r7 + 1 * r8 + 1 * r9

theorem cut5_0393 (x : Coord) (h : Valid x) : (551630 : ℤ) ≤ (-433 : ℤ) * x 0 + (-307 : ℤ) * x 1 + (-181 : ℤ) * x 2 + (-63 : ℤ) * x 3 + (41 : ℤ) * x 7 + (38 : ℤ) * x 19 + (-45 : ℤ) * x 21 + (55 : ℤ) * x 25 + (177 : ℤ) * x 26 + (296 : ℤ) * x 27 + (422 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank_115 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank5_0745 x h
  have r6 := rank5_0747 x h
  have r7 := rank_165 x h
  linear_combination 3 * r0 + 14 * r1 + 1 * r2 + 26 * r3 + 8 * r4 + 1 * r5 + 3 * r6 + 7 * r7

theorem cut5_0394 (x : Coord) (h : Valid x) : (546803 : ℤ) ≤ (-407 : ℤ) * x 0 + (-281 : ℤ) * x 1 + (-181 : ℤ) * x 2 + (-63 : ℤ) * x 3 + (-11 : ℤ) * x 7 + (27 : ℤ) * x 19 + (-46 : ℤ) * x 21 + (56 : ℤ) * x 25 + (181 : ℤ) * x 26 + (303 : ℤ) * x 27 + (422 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank_097 x h
  have r2 := rank5_0349 x h
  have r3 := rank_133 x h
  have r4 := rank_149 x h
  have r5 := rank5_0770 x h
  have r6 := rank5_0772 x h
  have r7 := rank_167 x h
  linear_combination 3 * r0 + 14 * r1 + 1 * r2 + 26 * r3 + 8 * r4 + 1 * r5 + 3 * r6 + 7 * r7

theorem cut5_0395 (x : Coord) (h : Valid x) : (642608 : ℤ) ≤ (-499 : ℤ) * x 0 + (-353 : ℤ) * x 1 + (-207 : ℤ) * x 2 + (-73 : ℤ) * x 3 + (31 : ℤ) * x 7 + (24 : ℤ) * x 21 + (-34 : ℤ) * x 22 + (96 : ℤ) * x 25 + (207 : ℤ) * x 26 + (331 : ℤ) * x 27 + (477 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0210 x h
  have r2 := rank5_0214 x h
  have r3 := rank_113 x h
  have r4 := rank5_0269 x h
  have r5 := rank_127 x h
  have r6 := rank_158 x h
  have r7 := rank_191 x h
  linear_combination 3 * r0 + 1 * r1 + 11 * r2 + 2 * r3 + 11 * r4 + 22 * r5 + 12 * r6 + 11 * r7

theorem cut5_0396 (x : Coord) (h : Valid x) : (648394 : ℤ) ≤ (-499 : ℤ) * x 0 + (-353 : ℤ) * x 1 + (-207 : ℤ) * x 2 + (-73 : ℤ) * x 3 + (31 : ℤ) * x 7 + (-20 : ℤ) * x 21 + (-34 : ℤ) * x 22 + (96 : ℤ) * x 25 + (207 : ℤ) * x 26 + (353 : ℤ) * x 27 + (499 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0210 x h
  have r2 := rank5_0214 x h
  have r3 := rank_113 x h
  have r4 := rank5_0269 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank_191 x h
  linear_combination 3 * r0 + 1 * r1 + 11 * r2 + 2 * r3 + 11 * r4 + 22 * r5 + 12 * r6 + 11 * r7

theorem cut5_0397 (x : Coord) (h : Valid x) : (817409 : ℤ) ≤ (-646 : ℤ) * x 0 + (-458 : ℤ) * x 1 + (-270 : ℤ) * x 2 + (-101 : ℤ) * x 3 + (33 : ℤ) * x 7 + (75 : ℤ) * x 14 + (6 : ℤ) * x 21 + (82 : ℤ) * x 25 + (270 : ℤ) * x 26 + (414 : ℤ) * x 27 + (595 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0147 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0242 x h
  have r5 := rank5_0417 x h
  have r6 := rank_127 x h
  have r7 := rank_151 x h
  have r8 := rank5_0781 x h
  have r9 := rank5_0878 x h
  linear_combination 3 * r0 + 7 * r1 + 7 * r2 + 7 * r3 + 7 * r4 + 32 * r5 + 2 * r6 + 12 * r7 + 10 * r8 + 7 * r9

theorem cut5_0398 (x : Coord) (h : Valid x) : (819139 : ℤ) ≤ (-646 : ℤ) * x 0 + (-458 : ℤ) * x 1 + (-270 : ℤ) * x 2 + (-101 : ℤ) * x 3 + (33 : ℤ) * x 7 + (65 : ℤ) * x 14 + (16 : ℤ) * x 21 + (82 : ℤ) * x 25 + (270 : ℤ) * x 26 + (414 : ℤ) * x 27 + (595 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0147 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0242 x h
  have r5 := rank5_0417 x h
  have r6 := rank_127 x h
  have r7 := rank_151 x h
  have r8 := rank_165 x h
  have r9 := rank5_0878 x h
  linear_combination 3 * r0 + 7 * r1 + 7 * r2 + 7 * r3 + 7 * r4 + 32 * r5 + 2 * r6 + 12 * r7 + 10 * r8 + 7 * r9

theorem cut5_0399 (x : Coord) (h : Valid x) : (255144 : ℤ) ≤ (-205 : ℤ) * x 0 + (-143 : ℤ) * x 1 + (-81 : ℤ) * x 2 + (-24 : ℤ) * x 3 + (24 : ℤ) * x 7 + (-24 : ℤ) * x 21 + (24 : ℤ) * x 25 + (81 : ℤ) * x 26 + (143 : ℤ) * x 27 + (205 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_136 x h
  have r3 := rank_140 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 3 * r0 + 7 * r1 + 6 * r2 + 7 * r3 + 5 * r4 + 3 * r5


end LeapsInBounds.Proofs.Golomb586Case5Direct
