/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank132
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0580 (x : Coord) (h : Valid x) : (1356154 : ℤ) ≤ (-1029 : ℤ) * x 0 + (-721 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (-87 : ℤ) * x 15 + (182 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0405 x h
  have r6 := rank5_0408 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  have r9 := rank_180 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 34 * r5 + 19 * r6 + 15 * r7 + 29 * r8 + 5 * r9

theorem cut5_0581 (x : Coord) (h : Valid x) : (1354456 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-42 : ℤ) * x 7 + (-49 : ℤ) * x 10 + (129 : ℤ) * x 21 + (154 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_119 x h
  have r6 := rank_146 x h
  have r7 := rank_175 x h
  have r8 := rank_180 x h
  have r9 := rank_194 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 14 * r7 + 5 * r8 + 15 * r9

theorem cut5_0582 (x : Coord) (h : Valid x) : (1355585 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (11 : ℤ) * x 7 + (-34 : ℤ) * x 10 + (129 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_120 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  have r8 := rank_180 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0583 (x : Coord) (h : Valid x) : (1370815 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (64 : ℤ) * x 7 + (-15 : ℤ) * x 14 + (144 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_121 x h
  have r6 := rank5_0677 x h
  have r7 := rank_176 x h
  have r8 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0584 (x : Coord) (h : Valid x) : (1378373 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (69 : ℤ) * x 7 + (-34 : ℤ) * x 11 + (129 : ℤ) * x 21 + (168 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_181 x h
  have r7 := rank_192 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 5 * r6 + 29 * r7

theorem cut5_0585 (x : Coord) (h : Valid x) : (1368216 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-45 : ℤ) * x 6 + (69 : ℤ) * x 7 + (129 : ℤ) * x 21 + (145 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank5_0173 x h
  have r3 := rank5_0269 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_175 x h
  have r7 := rank_180 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 23 * r6 + 5 * r7 + 6 * r8

theorem cut5_0586 (x : Coord) (h : Valid x) : (1815104 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (-151 : ℤ) * x 7 + (-66 : ℤ) * x 15 + (171 : ℤ) * x 21 + (237 : ℤ) * x 25 + (531 : ℤ) * x 26 + (943 : ℤ) * x 27 + (1355 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0398 x h
  have r6 := rank_118 x h
  have r7 := rank_142 x h
  have r8 := rank_146 x h
  have r9 := rank_191 x h
  have r10 := rank_194 x h
  linear_combination 5 * r0 + 3 * r1 + 15 * r2 + 31 * r3 + 14 * r4 + 66 * r5 + 6 * r6 + 5 * r7 + 15 * r8 + 31 * r9 + 15 * r10

theorem cut5_0587 (x : Coord) (h : Valid x) : (1823420 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (-151 : ℤ) * x 7 + (-66 : ℤ) * x 10 + (171 : ℤ) * x 21 + (237 : ℤ) * x 25 + (531 : ℤ) * x 26 + (943 : ℤ) * x 27 + (1355 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_118 x h
  have r6 := rank_142 x h
  have r7 := rank_146 x h
  have r8 := rank_191 x h
  have r9 := rank_194 x h
  linear_combination 5 * r0 + 3 * r1 + 15 * r2 + 31 * r3 + 14 * r4 + 72 * r5 + 5 * r6 + 15 * r7 + 31 * r8 + 15 * r9

theorem cut5_0588 (x : Coord) (h : Valid x) : (1828140 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-1015 : ℤ) * x 1 + (-603 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (24 : ℤ) * x 7 + (-66 : ℤ) * x 10 + (171 : ℤ) * x 21 + (206 : ℤ) * x 25 + (531 : ℤ) * x 26 + (943 : ℤ) * x 27 + (1355 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_120 x h
  have r5 := rank_142 x h
  have r6 := rank_146 x h
  have r7 := rank_175 x h
  have r8 := rank_194 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 31 * r7 + 15 * r8

theorem cut5_0589 (x : Coord) (h : Valid x) : (1837428 : ℤ) ≤ (-1427 : ℤ) * x 0 + (-1015 : ℤ) * x 1 + (-603 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (96 : ℤ) * x 7 + (-66 : ℤ) * x 10 + (171 : ℤ) * x 21 + (206 : ℤ) * x 25 + (531 : ℤ) * x 26 + (943 : ℤ) * x 27 + (1355 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_142 x h
  have r6 := rank_146 x h
  have r7 := rank_175 x h
  have r8 := rank_194 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 31 * r7 + 15 * r8

theorem cut5_0590 (x : Coord) (h : Valid x) : (1865397 : ℤ) ≤ (-1427 : ℤ) * x 0 + (-1015 : ℤ) * x 1 + (-603 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (-51 : ℤ) * x 4 + (96 : ℤ) * x 7 + (171 : ℤ) * x 21 + (237 : ℤ) * x 25 + (531 : ℤ) * x 26 + (943 : ℤ) * x 27 + (1355 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_144 x h
  have r6 := rank_148 x h
  have r7 := rank5_0921 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 46 * r7

theorem cut5_0591 (x : Coord) (h : Valid x) : (1368730 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-5 : ℤ) * x 5 + (69 : ℤ) * x 7 + (129 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0051 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank_176 x h
  have r8 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0592 (x : Coord) (h : Valid x) : (1476110 : ℤ) ≤ (-1090 : ℤ) * x 0 + (-758 : ℤ) * x 1 + (-478 : ℤ) * x 2 + (-151 : ℤ) * x 3 + (-59 : ℤ) * x 7 + (-61 : ℤ) * x 10 + (84 : ℤ) * x 21 + (187 : ℤ) * x 25 + (478 : ℤ) * x 26 + (758 : ℤ) * x 27 + (1090 : ℤ) * x 28 := by
  have r0 := rank5_0051 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0402 x h
  have r6 := rank_124 x h
  have r7 := rank5_0592 x h
  have r8 := rank_146 x h
  have r9 := rank_191 x h
  have r10 := rank_194 x h
  linear_combination 5 * r0 + 3 * r1 + 15 * r2 + 21 * r3 + 14 * r4 + 5 * r5 + 47 * r6 + 5 * r7 + 15 * r8 + 21 * r9 + 15 * r10

theorem cut5_0593 (x : Coord) (h : Valid x) : (1383153 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (69 : ℤ) * x 7 + (44 : ℤ) * x 17 + (-74 : ℤ) * x 21 + (139 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1058 : ℤ) * x 28 := by
  have r0 := rank5_0056 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0657 x h
  have r5 := rank_148 x h
  have r6 := rank5_0829 x h
  have r7 := rank_176 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 5 * r4 + 10 * r5 + 5 * r6 + 29 * r7

theorem cut5_0594 (x : Coord) (h : Valid x) : (3658750 : ℤ) ≤ (-2700 : ℤ) * x 0 + (-1878 : ℤ) * x 1 + (-1056 : ℤ) * x 2 + (-376 : ℤ) * x 3 + (-331 : ℤ) * x 7 + (5 : ℤ) * x 16 + (-196 : ℤ) * x 21 + (472 : ℤ) * x 25 + (1198 : ℤ) * x 26 + (2020 : ℤ) * x 27 + (2842 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 8 * r2 + 91 * r3 + 29 * r4 + 142 * r5 + 5 * r6 + 35 * r7 + 91 * r8

theorem cut5_0595 (x : Coord) (h : Valid x) : (3187750 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-294 : ℤ) * x 7 + (10 : ℤ) * x 15 + (-169 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := rank5_0925 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 26 * r4 + 123 * r5 + 35 * r6 + 74 * r7 + 5 * r8

theorem cut5_0596 (x : Coord) (h : Valid x) : (2700100 : ℤ) ≤ (-2086 : ℤ) * x 0 + (-1480 : ℤ) * x 1 + (-874 : ℤ) * x 2 + (-303 : ℤ) * x 3 + (163 : ℤ) * x 7 + (10 : ℤ) * x 15 + (-195 : ℤ) * x 21 + (325 : ℤ) * x 25 + (874 : ℤ) * x 26 + (1480 : ℤ) * x 27 + (2086 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0348 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank_173 x h
  have r8 := rank5_0925 x h
  linear_combination 5 * r0 + 5 * r1 + 67 * r2 + 5 * r3 + 12 * r4 + 116 * r5 + 35 * r6 + 53 * r7 + 5 * r8

theorem cut5_0597 (x : Coord) (h : Valid x) : (4138079 : ℤ) ≤ (-3075 : ℤ) * x 0 + (-2137 : ℤ) * x 1 + (-1209 : ℤ) * x 2 + (-414 : ℤ) * x 3 + (-284 : ℤ) * x 7 + (-272 : ℤ) * x 17 + (85 : ℤ) * x 21 + (574 : ℤ) * x 25 + (1357 : ℤ) * x 26 + (2290 : ℤ) * x 27 + (3085 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0117 x h
  have r2 := rank_100 x h
  have r3 := rank5_0213 x h
  have r4 := rank_110 x h
  have r5 := rank5_0299 x h
  have r6 := rank5_0362 x h
  have r7 := rank5_0458 x h
  have r8 := rank5_0637 x h
  have r9 := rank5_0639 x h
  have r10 := rank_157 x h
  have r11 := rank_185 x h
  have r12 := rank_189 x h
  have r13 := rank_196 x h
  have r14 := rank5_1010 x h
  have r15 := rank5_1061 x h
  linear_combination 5 * r0 + 10 * r1 + 70 * r2 + 17 * r3 + 24 * r4 + 41 * r5 + 5 * r6 + 143 * r7 + 10 * r8 + 40 * r9 + 5 * r10 + 15 * r11 + 29 * r12 + 45 * r13 + 5 * r14 + 5 * r15

theorem cut5_0598 (x : Coord) (h : Valid x) : (1747641 : ℤ) ≤ (-1359 : ℤ) * x 0 + (-965 : ℤ) * x 1 + (-571 : ℤ) * x 2 + (-222 : ℤ) * x 3 + (97 : ℤ) * x 7 + (45 : ℤ) * x 15 + (31 : ℤ) * x 21 + (197 : ℤ) * x 25 + (571 : ℤ) * x 26 + (891 : ℤ) * x 27 + (1285 : ℤ) * x 28 := by
  have r0 := rank5_0061 x h
  have r1 := rank5_0145 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank5_0587 x h
  have r6 := rank5_0705 x h
  have r7 := rank_173 x h
  have r8 := rank_174 x h
  have r9 := rank_176 x h
  have r10 := rank_181 x h
  linear_combination 5 * r0 + 20 * r1 + 28 * r2 + 13 * r3 + 64 * r4 + 10 * r5 + 20 * r6 + 12 * r7 + 10 * r8 + 5 * r9 + 10 * r10

theorem cut5_0599 (x : Coord) (h : Valid x) : (1764473 : ℤ) ≤ (-1359 : ℤ) * x 0 + (-965 : ℤ) * x 1 + (-571 : ℤ) * x 2 + (-222 : ℤ) * x 3 + (97 : ℤ) * x 7 + (45 : ℤ) * x 15 + (-97 : ℤ) * x 21 + (197 : ℤ) * x 25 + (571 : ℤ) * x 26 + (955 : ℤ) * x 27 + (1349 : ℤ) * x 28 := by
  have r0 := rank5_0061 x h
  have r1 := rank5_0145 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank5_0587 x h
  have r6 := rank5_0705 x h
  have r7 := rank_173 x h
  have r8 := rank_174 x h
  have r9 := rank_176 x h
  have r10 := rank_181 x h
  linear_combination 5 * r0 + 20 * r1 + 28 * r2 + 13 * r3 + 64 * r4 + 10 * r5 + 20 * r6 + 12 * r7 + 10 * r8 + 5 * r9 + 10 * r10


end LeapsInBounds.Proofs.Golomb586Case5Direct
