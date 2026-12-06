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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0840 (x : Coord) (h : Valid x) : (2271341 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-242 : ℤ) * x 3 + (122 : ℤ) * x 7 + (50 : ℤ) * x 20 + (61 : ℤ) * x 21 + (237 : ℤ) * x 25 + (751 : ℤ) * x 26 + (1151 : ℤ) * x 27 + (1665 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0593 x h
  have r5 := rank5_0601 x h
  have r6 := rank_173 x h
  have r7 := rank_174 x h
  linear_combination 5 * r0 + 63 * r1 + 18 * r2 + 89 * r3 + 5 * r4 + 20 * r5 + 52 * r6 + 5 * r7

theorem cut5_0841 (x : Coord) (h : Valid x) : (2279453 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (122 : ℤ) * x 7 + (-23 : ℤ) * x 16 + (79 : ℤ) * x 21 + (237 : ℤ) * x 25 + (751 : ℤ) * x 26 + (1176 : ℤ) * x 27 + (1690 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank5_0644 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 63 * r1 + 18 * r2 + 89 * r3 + 5 * r4 + 20 * r5 + 57 * r6

theorem cut5_0842 (x : Coord) (h : Valid x) : (1379352 : ℤ) ≤ (-1058 : ℤ) * x 0 + (-750 : ℤ) * x 1 + (-442 : ℤ) * x 2 + (-159 : ℤ) * x 3 + (-54 : ℤ) * x 7 + (82 : ℤ) * x 8 + (54 : ℤ) * x 21 + (159 : ℤ) * x 25 + (442 : ℤ) * x 26 + (718 : ℤ) * x 27 + (1008 : ℤ) * x 28 := by
  have r0 := rank_096 x h
  have r1 := rank_097 x h
  have r2 := rank_107 x h
  have r3 := rank_113 x h
  have r4 := rank5_0593 x h
  have r5 := rank5_0601 x h
  have r6 := rank5_0623 x h
  have r7 := rank_192 x h
  linear_combination 5 * r0 + 6 * r1 + 25 * r2 + 43 * r3 + 30 * r4 + 2 * r5 + 18 * r6 + 25 * r7

theorem cut5_0843 (x : Coord) (h : Valid x) : (442175 : ℤ) ≤ (-330 : ℤ) * x 0 + (-228 : ℤ) * x 1 + (-126 : ℤ) * x 2 + (-41 : ℤ) * x 3 + (-31 : ℤ) * x 7 + (-15 : ℤ) * x 12 + (-21 : ℤ) * x 21 + (57 : ℤ) * x 25 + (143 : ℤ) * x 26 + (245 : ℤ) * x 27 + (347 : ℤ) * x 28 := by
  have r0 := rank5_0093 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank5_0708 x h
  have r6 := rank5_0862 x h
  have r7 := rank_189 x h
  have r8 := rank5_0951 x h
  linear_combination 5 * r0 + 8 * r1 + 1 * r2 + 4 * r3 + 17 * r4 + 5 * r5 + 5 * r6 + 1 * r7 + 5 * r8

theorem cut5_0844 (x : Coord) (h : Valid x) : (766446 : ℤ) ≤ (-599 : ℤ) * x 0 + (-425 : ℤ) * x 1 + (-251 : ℤ) * x 2 + (-87 : ℤ) * x 3 + (57 : ℤ) * x 7 + (-15 : ℤ) * x 12 + (21 : ℤ) * x 21 + (92 : ℤ) * x 25 + (251 : ℤ) * x 26 + (391 : ℤ) * x 27 + (565 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_158 x h
  have r6 := rank5_0862 x h
  have r7 := rank_173 x h
  have r8 := rank_175 x h
  linear_combination 5 * r0 + 13 * r1 + 5 * r2 + 3 * r3 + 34 * r4 + 10 * r5 + 10 * r6 + 2 * r7 + 5 * r8

theorem cut5_0845 (x : Coord) (h : Valid x) : (312852 : ℤ) ≤ (-232 : ℤ) * x 0 + (-162 : ℤ) * x 1 + (-100 : ℤ) * x 2 + (-31 : ℤ) * x 3 + (-28 : ℤ) * x 5 + (6 : ℤ) * x 7 + (23 : ℤ) * x 21 + (41 : ℤ) * x 25 + (101 : ℤ) * x 26 + (156 : ℤ) * x 27 + (226 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0098 x h
  have r2 := rank5_0141 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0287 x h
  have r5 := rank_127 x h
  have r6 := rank5_0572 x h
  have r7 := rank_148 x h
  have r8 := rank5_0777 x h
  have r9 := rank_180 x h
  have r10 := rank5_0951 x h
  linear_combination 5 * r0 + 2 * r1 + 1 * r2 + 3 * r3 + 4 * r4 + 6 * r5 + 1 * r6 + 1 * r7 + 8 * r8 + 1 * r9 + 3 * r10

theorem cut5_0846 (x : Coord) (h : Valid x) : (544029 : ℤ) ≤ (-395 : ℤ) * x 0 + (-271 : ℤ) * x 1 + (-173 : ℤ) * x 2 + (-49 : ℤ) * x 3 + (-47 : ℤ) * x 5 + (-43 : ℤ) * x 21 + (77 : ℤ) * x 25 + (183 : ℤ) * x 26 + (297 : ℤ) * x 27 + (421 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0121 x h
  have r2 := rank5_0122 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_157 x h
  have r6 := rank5_0837 x h
  have r7 := rank5_0951 x h
  linear_combination 5 * r0 + 4 * r1 + 6 * r2 + 1 * r3 + 26 * r4 + 7 * r5 + 7 * r6 + 6 * r7

theorem cut5_0847 (x : Coord) (h : Valid x) : (551599 : ℤ) ≤ (-421 : ℤ) * x 0 + (-297 : ℤ) * x 1 + (-173 : ℤ) * x 2 + (-55 : ℤ) * x 3 + (-47 : ℤ) * x 5 + (58 : ℤ) * x 7 + (-43 : ℤ) * x 21 + (77 : ℤ) * x 25 + (183 : ℤ) * x 26 + (297 : ℤ) * x 27 + (421 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank5_0121 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_157 x h
  have r5 := rank5_0837 x h
  have r6 := rank5_0952 x h
  linear_combination 5 * r0 + 10 * r1 + 1 * r2 + 26 * r3 + 7 * r4 + 7 * r5 + 6 * r6

theorem cut5_0848 (x : Coord) (h : Valid x) : (767181 : ℤ) ≤ (-599 : ℤ) * x 0 + (-425 : ℤ) * x 1 + (-251 : ℤ) * x 2 + (-87 : ℤ) * x 3 + (-10 : ℤ) * x 5 + (57 : ℤ) * x 7 + (16 : ℤ) * x 21 + (92 : ℤ) * x 25 + (251 : ℤ) * x 26 + (391 : ℤ) * x 27 + (565 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 18 * r1 + 3 * r2 + 34 * r3 + 10 * r4 + 17 * r5

theorem cut5_0849 (x : Coord) (h : Valid x) : (1520469 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (34 : ℤ) * x 21 + (-10 : ℤ) * x 23 + (178 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0850 (x : Coord) (h : Valid x) : (1520007 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (41 : ℤ) * x 21 + (-17 : ℤ) * x 23 + (178 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank_158 x h
  have r5 := rank5_0840 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 7 * r5 + 26 * r6

theorem cut5_0851 (x : Coord) (h : Valid x) : (16473593 : ℤ) ≤ (-12196 : ℤ) * x 0 + (-8498 : ℤ) * x 1 + (-5382 : ℤ) * x 2 + (-1809 : ℤ) * x 3 + (-1032 : ℤ) * x 7 + (1756 : ℤ) * x 21 + (-913 : ℤ) * x 23 + (1834 : ℤ) * x 25 + (5474 : ℤ) * x 26 + (8536 : ℤ) * x 27 + (12230 : ℤ) * x 28 := by
  have r0 := rank5_0099 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0340 x h
  have r6 := rank5_0569 x h
  have r7 := rank5_0572 x h
  have r8 := rank5_0604 x h
  have r9 := rank5_0629 x h
  have r10 := rank5_0746 x h
  have r11 := rank5_0776 x h
  have r12 := rank5_0777 x h
  have r13 := rank_180 x h
  have r14 := rank5_0978 x h
  have r15 := rank5_1048 x h
  linear_combination 5 * r0 + 156 * r1 + 221 * r2 + 84 * r3 + 590 * r4 + 20 * r5 + 20 * r6 + 1 * r7 + 4 * r8 + 34 * r9 + 33 * r10 + 33 * r11 + 582 * r12 + 26 * r13 + 20 * r14 + 20 * r15

theorem cut5_0852 (x : Coord) (h : Valid x) : (1374362 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-163 : ℤ) * x 7 + (39 : ℤ) * x 15 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0101 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank5_0918 x h
  have r7 := rank5_0925 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 29 * r6 + 5 * r7

theorem cut5_0853 (x : Coord) (h : Valid x) : (1369785 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-139 : ℤ) * x 7 + (15 : ℤ) * x 14 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_150 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0854 (x : Coord) (h : Valid x) : (1369785 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (-15 : ℤ) * x 19 + (-74 : ℤ) * x 21 + (193 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_157 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0855 (x : Coord) (h : Valid x) : (1368614 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-135 : ℤ) * x 7 + (11 : ℤ) * x 12 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0856 (x : Coord) (h : Valid x) : (1371971 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (-34 : ℤ) * x 15 + (-40 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0477 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 34 * r4 + 19 * r5 + 15 * r6 + 34 * r7

theorem cut5_0857 (x : Coord) (h : Valid x) : (1370305 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (-34 : ℤ) * x 17 + (-40 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0858 (x : Coord) (h : Valid x) : (1376357 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (-34 : ℤ) * x 10 + (-40 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0859 (x : Coord) (h : Valid x) : (1361145 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-109 : ℤ) * x 7 + (-74 : ℤ) * x 21 + (-15 : ℤ) * x 24 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0106 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_144 x h
  have r6 := rank_185 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 17 * r1 + 19 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 15 * r6 + 19 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
