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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank090
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0260 (x : Coord) (h : Valid x) : (82281 : ℤ) ≤ (-63 : ℤ) * x 0 + (-45 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (2 : ℤ) * x 7 + (3 : ℤ) * x 18 + (7 : ℤ) * x 21 + (9 : ℤ) * x 25 + (24 : ℤ) * x 26 + (42 : ℤ) * x 27 + (59 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_102 x h
  have r2 := rank5_0246 x h
  have r3 := rank_121 x h
  have r4 := rank_142 x h
  have r5 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0261 (x : Coord) (h : Valid x) : (82671 : ℤ) ≤ (-63 : ℤ) * x 0 + (-45 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (2 : ℤ) * x 7 + (3 : ℤ) * x 18 + (4 : ℤ) * x 21 + (9 : ℤ) * x 25 + (27 : ℤ) * x 26 + (42 : ℤ) * x 27 + (59 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_102 x h
  have r2 := rank5_0246 x h
  have r3 := rank_127 x h
  have r4 := rank_142 x h
  have r5 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0262 (x : Coord) (h : Valid x) : (45920 : ℤ) ≤ (-34 : ℤ) * x 0 + (-24 : ℤ) * x 1 + (-15 : ℤ) * x 2 + (-6 : ℤ) * x 3 + (-3 : ℤ) * x 7 + (4 : ℤ) * x 12 + (-1 : ℤ) * x 21 + (5 : ℤ) * x 25 + (15 : ℤ) * x 26 + (25 : ℤ) * x 27 + (34 : ℤ) * x 28 := by
  have r0 := rank5_0184 x h
  have r1 := rank_115 x h
  have r2 := rank5_0474 x h
  have r3 := rank5_0606 x h
  have r4 := rank_181 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 1 * r4

theorem cut5_0263 (x : Coord) (h : Valid x) : (45791 : ℤ) ≤ (-34 : ℤ) * x 0 + (-25 : ℤ) * x 1 + (-15 : ℤ) * x 2 + (-5 : ℤ) * x 3 + (1 : ℤ) * x 7 + (-4 : ℤ) * x 16 + (4 : ℤ) * x 21 + (6 : ℤ) * x 25 + (14 : ℤ) * x 26 + (24 : ℤ) * x 27 + (34 : ℤ) * x 28 := by
  have r0 := rank5_0196 x h
  have r1 := rank5_0285 x h
  have r2 := rank5_0397 x h
  have r3 := rank5_0643 x h
  have r4 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 1 * r4

theorem cut5_0264 (x : Coord) (h : Valid x) : (45920 : ℤ) ≤ (-34 : ℤ) * x 0 + (-25 : ℤ) * x 1 + (-15 : ℤ) * x 2 + (-5 : ℤ) * x 3 + (1 : ℤ) * x 7 + (-4 : ℤ) * x 16 + (3 : ℤ) * x 21 + (6 : ℤ) * x 25 + (15 : ℤ) * x 26 + (24 : ℤ) * x 27 + (34 : ℤ) * x 28 := by
  have r0 := rank5_0196 x h
  have r1 := rank5_0285 x h
  have r2 := rank5_0435 x h
  have r3 := rank5_0643 x h
  have r4 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 1 * r4

theorem cut5_0265 (x : Coord) (h : Valid x) : (481918 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-151 : ℤ) * x 2 + (-64 : ℤ) * x 3 + (-33 : ℤ) * x 7 + (-30 : ℤ) * x 21 + (30 : ℤ) * x 24 + (64 : ℤ) * x 25 + (156 : ℤ) * x 26 + (255 : ℤ) * x 27 + (359 : ℤ) * x 28 := by
  have r0 := rank5_0200 x h
  have r1 := rank5_0201 x h
  have r2 := rank_113 x h
  have r3 := rank5_0438 x h
  have r4 := rank_133 x h
  have r5 := rank_146 x h
  have r6 := rank5_0949 x h
  have r7 := rank5_0957 x h
  linear_combination 1 * r0 + 12 * r1 + 3 * r2 + 5 * r3 + 14 * r4 + 5 * r5 + 7 * r6 + 5 * r7

theorem cut5_0266 (x : Coord) (h : Valid x) : (83545 : ℤ) ≤ (-60 : ℤ) * x 0 + (-42 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (-6 : ℤ) * x 21 + (5 : ℤ) * x 24 + (11 : ℤ) * x 25 + (27 : ℤ) * x 26 + (45 : ℤ) * x 27 + (62 : ℤ) * x 28 := by
  have r0 := rank5_0201 x h
  have r1 := rank5_0202 x h
  have r2 := rank5_0246 x h
  have r3 := rank_133 x h
  have r4 := rank_146 x h
  have r5 := rank5_0949 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut5_0267 (x : Coord) (h : Valid x) : (83560 : ℤ) ≤ (-60 : ℤ) * x 0 + (-42 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (-6 : ℤ) * x 21 + (5 : ℤ) * x 24 + (10 : ℤ) * x 25 + (27 : ℤ) * x 26 + (45 : ℤ) * x 27 + (63 : ℤ) * x 28 := by
  have r0 := rank5_0201 x h
  have r1 := rank5_0204 x h
  have r2 := rank_113 x h
  have r3 := rank_133 x h
  have r4 := rank_146 x h
  have r5 := rank5_0893 x h
  have r6 := rank5_0949 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 1 * r5 + 1 * r6

theorem cut5_0268 (x : Coord) (h : Valid x) : (2364749 : ℤ) ≤ (-1735 : ℤ) * x 0 + (-1213 : ℤ) * x 1 + (-774 : ℤ) * x 2 + (-255 : ℤ) * x 3 + (-102 : ℤ) * x 7 + (-191 : ℤ) * x 19 + (161 : ℤ) * x 21 + (255 : ℤ) * x 25 + (777 : ℤ) * x 26 + (1279 : ℤ) * x 27 + (1798 : ℤ) * x 28 := by
  have r0 := rank5_0019 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank5_0288 x h
  have r6 := rank_127 x h
  have r7 := rank5_0453 x h
  have r8 := rank5_0852 x h
  have r9 := rank_171 x h
  have r10 := rank_180 x h
  have r11 := rank5_0876 x h
  have r12 := rank5_1051 x h
  linear_combination 2 * r0 + 50 * r1 + 14 * r2 + 3 * r3 + 69 * r4 + 3 * r5 + 14 * r6 + 6 * r7 + 3 * r8 + 83 * r9 + 5 * r10 + 6 * r11 + 3 * r12

theorem cut5_0269 (x : Coord) (h : Valid x) : (212173 : ℤ) ≤ (-165 : ℤ) * x 0 + (-117 : ℤ) * x 1 + (-70 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (6 : ℤ) * x 7 + (8 : ℤ) * x 16 + (18 : ℤ) * x 21 + (24 : ℤ) * x 25 + (62 : ℤ) * x 26 + (106 : ℤ) * x 27 + (154 : ℤ) * x 28 := by
  have r0 := rank5_0025 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank5_0723 x h
  have r6 := rank5_0766 x h
  have r7 := rank5_0767 x h
  have r8 := rank_181 x h
  linear_combination 2 * r0 + 2 * r1 + 2 * r2 + 2 * r3 + 8 * r4 + 2 * r5 + 1 * r6 + 3 * r7 + 2 * r8

theorem cut5_0270 (x : Coord) (h : Valid x) : (2561373 : ℤ) ≤ (-1891 : ℤ) * x 0 + (-1303 : ℤ) * x 1 + (-740 : ℤ) * x 2 + (-250 : ℤ) * x 3 + (-210 : ℤ) * x 7 + (-184 : ℤ) * x 14 + (92 : ℤ) * x 21 + (344 : ℤ) * x 25 + (840 : ℤ) * x 26 + (1386 : ℤ) * x 27 + (1916 : ℤ) * x 28 := by
  have r0 := rank5_0026 x h
  have r1 := rank5_0034 x h
  have r2 := rank5_0150 x h
  have r3 := rank_097 x h
  have r4 := rank_101 x h
  have r5 := rank5_0262 x h
  have r6 := rank_112 x h
  have r7 := rank5_0436 x h
  have r8 := rank5_0440 x h
  have r9 := rank5_0458 x h
  have r10 := rank_161 x h
  have r11 := rank5_0945 x h
  linear_combination 2 * r0 + 12 * r1 + 2 * r2 + 4 * r3 + 48 * r4 + 25 * r5 + 9 * r6 + 2 * r7 + 40 * r8 + 58 * r9 + 42 * r10 + 50 * r11

theorem cut5_0271 (x : Coord) (h : Valid x) : (662737 : ℤ) ≤ (-491 : ℤ) * x 0 + (-343 : ℤ) * x 1 + (-216 : ℤ) * x 2 + (-68 : ℤ) * x 3 + (-10 : ℤ) * x 7 + (-64 : ℤ) * x 15 + (52 : ℤ) * x 21 + (90 : ℤ) * x 25 + (216 : ℤ) * x 26 + (346 : ℤ) * x 27 + (488 : ℤ) * x 28 := by
  have r0 := rank5_0032 x h
  have r1 := rank_100 x h
  have r2 := rank5_0179 x h
  have r3 := rank5_0180 x h
  have r4 := rank5_0260 x h
  have r5 := rank5_0261 x h
  have r6 := rank5_0449 x h
  have r7 := rank5_0464 x h
  have r8 := rank_142 x h
  have r9 := rank5_0730 x h
  have r10 := rank_187 x h
  have r11 := rank_191 x h
  linear_combination 2 * r0 + 10 * r1 + 2 * r2 + 4 * r3 + 3 * r4 + 5 * r5 + 18 * r6 + 6 * r7 + 2 * r8 + 6 * r9 + 2 * r10 + 14 * r11

theorem cut5_0272 (x : Coord) (h : Valid x) : (2611772 : ℤ) ≤ (-1961 : ℤ) * x 0 + (-1377 : ℤ) * x 1 + (-820 : ℤ) * x 2 + (-246 : ℤ) * x 3 + (42 : ℤ) * x 7 + (-315 : ℤ) * x 14 + (100 : ℤ) * x 21 + (335 : ℤ) * x 25 + (830 : ℤ) * x 26 + (1414 : ℤ) * x 27 + (1998 : ℤ) * x 28 := by
  have r0 := rank5_0035 x h
  have r1 := rank_095 x h
  have r2 := rank5_0149 x h
  have r3 := rank5_0169 x h
  have r4 := rank_100 x h
  have r5 := rank5_0262 x h
  have r6 := rank5_0275 x h
  have r7 := rank5_0497 x h
  have r8 := rank5_0505 x h
  have r9 := rank5_0655 x h
  have r10 := rank5_0677 x h
  have r11 := rank_161 x h
  have r12 := rank5_0717 x h
  have r13 := rank5_0945 x h
  linear_combination 2 * r0 + 10 * r1 + 2 * r2 + 52 * r3 + 2 * r4 + 27 * r5 + 35 * r6 + 32 * r7 + 20 * r8 + 10 * r9 + 11 * r10 + 15 * r11 + 20 * r12 + 54 * r13

theorem cut5_0273 (x : Coord) (h : Valid x) : (239797 : ℤ) ≤ (-179 : ℤ) * x 0 + (-125 : ℤ) * x 1 + (-75 : ℤ) * x 2 + (-25 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (-27 : ℤ) * x 19 + (14 : ℤ) * x 21 + (27 : ℤ) * x 25 + (78 : ℤ) * x 26 + (132 : ℤ) * x 27 + (186 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank_139 x h
  have r6 := rank5_0835 x h
  have r7 := rank5_0851 x h
  have r8 := rank5_0853 x h
  have r9 := rank_194 x h
  have r10 := rank5_0921 x h
  linear_combination 2 * r0 + 2 * r1 + 3 * r2 + 4 * r3 + 3 * r4 + 3 * r5 + 3 * r6 + 2 * r7 + 2 * r8 + 2 * r9 + 1 * r10

theorem cut5_0274 (x : Coord) (h : Valid x) : (799277 : ℤ) ≤ (-620 : ℤ) * x 0 + (-440 : ℤ) * x 1 + (-260 : ℤ) * x 2 + (-90 : ℤ) * x 3 + (24 : ℤ) * x 7 + (-11 : ℤ) * x 16 + (81 : ℤ) * x 21 + (80 : ℤ) * x 25 + (232 : ℤ) * x 26 + (412 : ℤ) * x 27 + (592 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_095 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_107 x h
  have r5 := rank5_0285 x h
  have r6 := rank_121 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  have r9 := rank_181 x h
  linear_combination 2 * r0 + 1 * r1 + 9 * r2 + 1 * r3 + 9 * r4 + 11 * r5 + 28 * r6 + 10 * r7 + 9 * r8 + 10 * r9

theorem cut5_0275 (x : Coord) (h : Valid x) : (683039 : ℤ) ≤ (-503 : ℤ) * x 0 + (-349 : ℤ) * x 1 + (-195 : ℤ) * x 2 + (-71 : ℤ) * x 3 + (-29 : ℤ) * x 6 + (-65 : ℤ) * x 7 + (65 : ℤ) * x 21 + (100 : ℤ) * x 25 + (195 : ℤ) * x 26 + (349 : ℤ) * x 27 + (503 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_102 x h
  have r3 := rank_111 x h
  have r4 := rank_118 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  linear_combination 2 * r0 + 3 * r1 + 7 * r2 + 11 * r3 + 30 * r4 + 6 * r5 + 18 * r6

theorem cut5_0276 (x : Coord) (h : Valid x) : (686849 : ℤ) ≤ (-503 : ℤ) * x 0 + (-349 : ℤ) * x 1 + (-195 : ℤ) * x 2 + (-71 : ℤ) * x 3 + (-29 : ℤ) * x 6 + (-65 : ℤ) * x 7 + (35 : ℤ) * x 21 + (100 : ℤ) * x 25 + (225 : ℤ) * x 26 + (349 : ℤ) * x 27 + (503 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_102 x h
  have r3 := rank_111 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  linear_combination 2 * r0 + 3 * r1 + 7 * r2 + 11 * r3 + 30 * r4 + 6 * r5 + 18 * r6

theorem cut5_0277 (x : Coord) (h : Valid x) : (690689 : ℤ) ≤ (-503 : ℤ) * x 0 + (-349 : ℤ) * x 1 + (-195 : ℤ) * x 2 + (-71 : ℤ) * x 3 + (-29 : ℤ) * x 6 + (-65 : ℤ) * x 7 + (5 : ℤ) * x 21 + (100 : ℤ) * x 25 + (225 : ℤ) * x 26 + (379 : ℤ) * x 27 + (503 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_102 x h
  have r3 := rank_111 x h
  have r4 := rank5_0458 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  linear_combination 2 * r0 + 3 * r1 + 7 * r2 + 11 * r3 + 30 * r4 + 6 * r5 + 18 * r6

theorem cut5_0278 (x : Coord) (h : Valid x) : (679587 : ℤ) ≤ (-497 : ℤ) * x 0 + (-349 : ℤ) * x 1 + (-208 : ℤ) * x 2 + (-74 : ℤ) * x 3 + (-60 : ℤ) * x 7 + (-46 : ℤ) * x 19 + (74 : ℤ) * x 21 + (74 : ℤ) * x 25 + (222 : ℤ) * x 26 + (360 : ℤ) * x 27 + (504 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0765 x h
  have r6 := rank5_0786 x h
  have r7 := rank5_0826 x h
  have r8 := rank5_0875 x h
  have r9 := rank_180 x h
  have r10 := rank5_1051 x h
  linear_combination 2 * r0 + 4 * r1 + 12 * r2 + 16 * r3 + 10 * r4 + 6 * r5 + 4 * r6 + 4 * r7 + 7 * r8 + 5 * r9 + 4 * r10

theorem cut5_0279 (x : Coord) (h : Valid x) : (275862 : ℤ) ≤ (-204 : ℤ) * x 0 + (-140 : ℤ) * x 1 + (-85 : ℤ) * x 2 + (-26 : ℤ) * x 3 + (-12 : ℤ) * x 7 + (-24 : ℤ) * x 9 + (25 : ℤ) * x 21 + (32 : ℤ) * x 25 + (85 : ℤ) * x 26 + (145 : ℤ) * x 27 + (204 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_119 x h
  have r4 := rank5_0713 x h
  have r5 := rank5_0764 x h
  have r6 := rank5_0826 x h
  linear_combination 2 * r0 + 6 * r1 + 4 * r2 + 9 * r3 + 2 * r4 + 4 * r5 + 5 * r6


end LeapsInBounds.Proofs.Golomb586Case5Direct
