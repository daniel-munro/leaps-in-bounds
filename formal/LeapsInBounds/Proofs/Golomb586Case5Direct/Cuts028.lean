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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0560 (x : Coord) (h : Valid x) : (1355016 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (69 : ℤ) * x 7 + (-36 : ℤ) * x 17 + (126 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0561 (x : Coord) (h : Valid x) : (1367130 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-5 : ℤ) * x 5 + (74 : ℤ) * x 7 + (124 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_176 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0562 (x : Coord) (h : Valid x) : (1254773 : ℤ) ≤ (-940 : ℤ) * x 0 + (-656 : ℤ) * x 1 + (-372 : ℤ) * x 2 + (-127 : ℤ) * x 3 + (-119 : ℤ) * x 7 + (112 : ℤ) * x 21 + (127 : ℤ) * x 25 + (379 : ℤ) * x 26 + (656 : ℤ) * x 27 + (940 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_115 x h
  have r6 := rank_118 x h
  have r7 := rank5_0434 x h
  have r8 := rank_148 x h
  have r9 := rank5_0790 x h
  have r10 := rank_180 x h
  have r11 := rank5_1055 x h
  linear_combination 5 * r0 + 5 * r1 + 2 * r2 + 26 * r3 + 10 * r4 + 12 * r5 + 32 * r6 + 2 * r7 + 15 * r8 + 5 * r9 + 21 * r10 + 7 * r11

theorem cut5_0563 (x : Coord) (h : Valid x) : (761930 : ℤ) ≤ (-564 : ℤ) * x 0 + (-386 : ℤ) * x 1 + (-238 : ℤ) * x 2 + (-69 : ℤ) * x 3 + (-17 : ℤ) * x 7 + (-71 : ℤ) * x 9 + (29 : ℤ) * x 21 + (89 : ℤ) * x 25 + (259 : ℤ) * x 26 + (395 : ℤ) * x 27 + (573 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_124 x h
  have r4 := rank_157 x h
  have r5 := rank5_0764 x h
  have r6 := rank5_0783 x h
  have r7 := rank5_0863 x h
  linear_combination 5 * r0 + 18 * r1 + 7 * r2 + 30 * r3 + 8 * r4 + 7 * r5 + 5 * r6 + 9 * r7

theorem cut5_0564 (x : Coord) (h : Valid x) : (1048127 : ℤ) ≤ (-817 : ℤ) * x 0 + (-573 : ℤ) * x 1 + (-329 : ℤ) * x 2 + (-107 : ℤ) * x 3 + (82 : ℤ) * x 7 + (-86 : ℤ) * x 9 + (70 : ℤ) * x 21 + (122 : ℤ) * x 25 + (302 : ℤ) * x 26 + (546 : ℤ) * x 27 + (790 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_157 x h
  have r5 := rank5_0850 x h
  have r6 := rank5_0863 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0565 (x : Coord) (h : Valid x) : (1051068 : ℤ) ≤ (-817 : ℤ) * x 0 + (-573 : ℤ) * x 1 + (-346 : ℤ) * x 2 + (-107 : ℤ) * x 3 + (82 : ℤ) * x 7 + (-69 : ℤ) * x 9 + (70 : ℤ) * x 21 + (122 : ℤ) * x 25 + (302 : ℤ) * x 26 + (546 : ℤ) * x 27 + (790 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_157 x h
  have r5 := rank5_0850 x h
  have r6 := rank_171 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0566 (x : Coord) (h : Valid x) : (1054497 : ℤ) ≤ (-817 : ℤ) * x 0 + (-573 : ℤ) * x 1 + (-329 : ℤ) * x 2 + (-107 : ℤ) * x 3 + (82 : ℤ) * x 7 + (-86 : ℤ) * x 9 + (21 : ℤ) * x 21 + (122 : ℤ) * x 25 + (351 : ℤ) * x 26 + (546 : ℤ) * x 27 + (790 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank5_0850 x h
  have r6 := rank5_0863 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0567 (x : Coord) (h : Valid x) : (1057438 : ℤ) ≤ (-817 : ℤ) * x 0 + (-573 : ℤ) * x 1 + (-346 : ℤ) * x 2 + (-107 : ℤ) * x 3 + (82 : ℤ) * x 7 + (-69 : ℤ) * x 9 + (21 : ℤ) * x 21 + (122 : ℤ) * x 25 + (351 : ℤ) * x 26 + (546 : ℤ) * x 27 + (790 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank5_0850 x h
  have r6 := rank_171 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0568 (x : Coord) (h : Valid x) : (1067384 : ℤ) ≤ (-817 : ℤ) * x 0 + (-573 : ℤ) * x 1 + (-329 : ℤ) * x 2 + (-107 : ℤ) * x 3 + (82 : ℤ) * x 7 + (-86 : ℤ) * x 9 + (-77 : ℤ) * x 21 + (122 : ℤ) * x 25 + (351 : ℤ) * x 26 + (595 : ℤ) * x 27 + (839 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_157 x h
  have r5 := rank5_0850 x h
  have r6 := rank5_0863 x h
  linear_combination 5 * r0 + 28 * r1 + 3 * r2 + 49 * r3 + 15 * r4 + 5 * r5 + 17 * r6

theorem cut5_0569 (x : Coord) (h : Valid x) : (1352272 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-5 : ℤ) * x 5 + (74 : ℤ) * x 7 + (90 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 34 * r5

theorem cut5_0570 (x : Coord) (h : Valid x) : (1370379 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (74 : ℤ) * x 7 + (-39 : ℤ) * x 11 + (37 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0664 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 5 * r4 + 10 * r5 + 34 * r6

theorem cut5_0571 (x : Coord) (h : Valid x) : (1537542 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-98 : ℤ) * x 21 + (-5 : ℤ) * x 23 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0572 (x : Coord) (h : Valid x) : (1349331 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-129 : ℤ) * x 7 + (42 : ℤ) * x 21 + (56 : ℤ) * x 22 + (139 : ℤ) * x 25 + (447 : ℤ) * x 26 + (691 : ℤ) * x 27 + (999 : ℤ) * x 28 := by
  have r0 := rank5_0045 x h
  have r1 := rank_097 x h
  have r2 := rank_104 x h
  have r3 := rank_106 x h
  have r4 := rank5_0238 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank_177 x h
  have r8 := rank_180 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0573 (x : Coord) (h : Valid x) : (1815957 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (-243 : ℤ) * x 7 + (123 : ℤ) * x 13 + (48 : ℤ) * x 21 + (191 : ℤ) * x 25 + (603 : ℤ) * x 26 + (943 : ℤ) * x 27 + (1355 : ℤ) * x 28 := by
  have r0 := rank5_0045 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0423 x h
  have r5 := rank5_0444 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 51 * r4 + 21 * r5 + 5 * r6 + 15 * r7 + 46 * r8

theorem cut5_0574 (x : Coord) (h : Valid x) : (1813269 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (-171 : ℤ) * x 7 + (51 : ℤ) * x 18 + (48 : ℤ) * x 21 + (191 : ℤ) * x 25 + (603 : ℤ) * x 26 + (943 : ℤ) * x 27 + (1355 : ℤ) * x 28 := by
  have r0 := rank5_0045 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_177 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 46 * r7

theorem cut5_0575 (x : Coord) (h : Valid x) : (1351963 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-95 : ℤ) * x 7 + (-34 : ℤ) * x 11 + (42 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0045 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  have r7 := rank_191 x h
  linear_combination 5 * r0 + 31 * r1 + 5 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 29 * r6 + 5 * r7

theorem cut5_0576 (x : Coord) (h : Valid x) : (545729 : ℤ) ≤ (-426 : ℤ) * x 0 + (-300 : ℤ) * x 1 + (-174 : ℤ) * x 2 + (-58 : ℤ) * x 3 + (-18 : ℤ) * x 7 + (34 : ℤ) * x 8 + (28 : ℤ) * x 21 + (48 : ℤ) * x 25 + (174 : ℤ) * x 26 + (286 : ℤ) * x 27 + (406 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_107 x h
  have r4 := rank_113 x h
  have r5 := rank5_0593 x h
  have r6 := rank5_0601 x h
  have r7 := rank5_0623 x h
  have r8 := rank_176 x h
  have r9 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 5 * r2 + 5 * r3 + 16 * r4 + 5 * r5 + 9 * r6 + 6 * r7 + 5 * r8 + 5 * r9

theorem cut5_0577 (x : Coord) (h : Valid x) : (1365782 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-144 : ℤ) * x 3 + (-29 : ℤ) * x 6 + (64 : ℤ) * x 7 + (129 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0173 x h
  have r4 := rank_102 x h
  have r5 := rank_113 x h
  have r6 := rank_121 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  have r9 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 5 * r2 + 24 * r3 + 5 * r4 + 11 * r5 + 53 * r6 + 15 * r7 + 29 * r8 + 5 * r9

theorem cut5_0578 (x : Coord) (h : Valid x) : (1191698 : ℤ) ≤ (-885 : ℤ) * x 0 + (-655 : ℤ) * x 1 + (-387 : ℤ) * x 2 + (-119 : ℤ) * x 3 + (-25 : ℤ) * x 6 + (-18 : ℤ) * x 7 + (119 : ℤ) * x 21 + (119 : ℤ) * x 25 + (349 : ℤ) * x 26 + (617 : ℤ) * x 27 + (885 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_102 x h
  have r4 := rank5_0269 x h
  have r5 := rank5_0290 x h
  have r6 := rank_120 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  have r9 := rank_180 x h
  have r10 := rank5_1055 x h
  linear_combination 5 * r0 + 2 * r1 + 20 * r2 + 9 * r3 + 11 * r4 + 5 * r5 + 38 * r6 + 15 * r7 + 4 * r8 + 20 * r9 + 5 * r10

theorem cut5_0579 (x : Coord) (h : Valid x) : (1362691 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-144 : ℤ) * x 3 + (64 : ℤ) * x 7 + (-53 : ℤ) * x 15 + (153 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0050 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0400 x h
  have r6 := rank5_0408 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  have r9 := rank_181 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 29 * r5 + 24 * r6 + 15 * r7 + 29 * r8 + 5 * r9


end LeapsInBounds.Proofs.Golomb586Case5Direct
