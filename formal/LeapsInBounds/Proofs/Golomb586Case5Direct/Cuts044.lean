/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0880 (x : Coord) (h : Valid x) : (1385838 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-168 : ℤ) * x 3 + (-76 : ℤ) * x 7 + (34 : ℤ) * x 17 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  have r7 := rank_192 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 5 * r6 + 29 * r7

theorem cut5_0881 (x : Coord) (h : Valid x) : (1380647 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-76 : ℤ) * x 7 + (39 : ℤ) * x 10 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank_190 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0882 (x : Coord) (h : Valid x) : (1354908 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-134 : ℤ) * x 3 + (-145 : ℤ) * x 7 + (16 : ℤ) * x 12 + (32 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0428 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 5 * r4 + 48 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0883 (x : Coord) (h : Valid x) : (1369149 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-140 : ℤ) * x 7 + (16 : ℤ) * x 12 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0473 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 5 * r4 + 48 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0884 (x : Coord) (h : Valid x) : (1378231 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-413 : ℤ) * x 2 + (-168 : ℤ) * x 3 + (-121 : ℤ) * x 7 + (45 : ℤ) * x 12 + (-74 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0473 x h
  have r5 := rank_133 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  have r8 := rank_192 x h
  linear_combination 5 * r0 + 2 * r1 + 34 * r2 + 11 * r3 + 34 * r4 + 19 * r5 + 15 * r6 + 5 * r7 + 29 * r8

theorem cut5_0885 (x : Coord) (h : Valid x) : (1809068 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-140 : ℤ) * x 3 + (-243 : ℤ) * x 7 + (72 : ℤ) * x 13 + (1 : ℤ) * x 21 + (196 : ℤ) * x 25 + (603 : ℤ) * x 26 + (964 : ℤ) * x 27 + (1376 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0419 x h
  have r5 := rank5_0486 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 51 * r4 + 21 * r5 + 5 * r6 + 15 * r7 + 46 * r8

theorem cut5_0886 (x : Coord) (h : Valid x) : (1813844 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (-171 : ℤ) * x 7 + (51 : ℤ) * x 18 + (43 : ℤ) * x 21 + (196 : ℤ) * x 25 + (603 : ℤ) * x 26 + (943 : ℤ) * x 27 + (1355 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_177 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 46 * r7

theorem cut5_0887 (x : Coord) (h : Valid x) : (1823060 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (-171 : ℤ) * x 7 + (51 : ℤ) * x 18 + (-29 : ℤ) * x 21 + (196 : ℤ) * x 25 + (603 : ℤ) * x 26 + (1015 : ℤ) * x 27 + (1355 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0458 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_177 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 46 * r7

theorem cut5_0888 (x : Coord) (h : Valid x) : (1832348 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (-171 : ℤ) * x 7 + (51 : ℤ) * x 18 + (-101 : ℤ) * x 21 + (196 : ℤ) * x 25 + (603 : ℤ) * x 26 + (1015 : ℤ) * x 27 + (1427 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_177 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 46 * r7

theorem cut5_0889 (x : Coord) (h : Valid x) : (1840490 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (-171 : ℤ) * x 7 + (5 : ℤ) * x 18 + (-101 : ℤ) * x 21 + (242 : ℤ) * x 25 + (603 : ℤ) * x 26 + (1015 : ℤ) * x 27 + (1427 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 46 * r7

theorem cut5_0890 (x : Coord) (h : Valid x) : (1865972 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (-171 : ℤ) * x 7 + (-101 : ℤ) * x 21 + (51 : ℤ) * x 24 + (242 : ℤ) * x 25 + (603 : ℤ) * x 26 + (1015 : ℤ) * x 27 + (1427 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank5_0949 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 46 * r7

theorem cut5_0891 (x : Coord) (h : Valid x) : (1841708 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-603 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (-99 : ℤ) * x 7 + (51 : ℤ) * x 18 + (-101 : ℤ) * x 21 + (196 : ℤ) * x 25 + (603 : ℤ) * x 26 + (1015 : ℤ) * x 27 + (1427 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_177 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 46 * r7

theorem cut5_0892 (x : Coord) (h : Valid x) : (1879242 : ℤ) ≤ (-1355 : ℤ) * x 0 + (-943 : ℤ) * x 1 + (-603 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (-99 : ℤ) * x 7 + (-147 : ℤ) * x 21 + (97 : ℤ) * x 24 + (242 : ℤ) * x 25 + (603 : ℤ) * x 26 + (1015 : ℤ) * x 27 + (1427 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank5_0201 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank5_0949 x h
  linear_combination 5 * r0 + 3 * r1 + 46 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 46 * r7

theorem cut5_0893 (x : Coord) (h : Valid x) : (1654089 : ℤ) ≤ (-1190 : ℤ) * x 0 + (-826 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-219 : ℤ) * x 3 + (-78 : ℤ) * x 7 + (-144 : ℤ) * x 21 + (79 : ℤ) * x 24 + (224 : ℤ) * x 25 + (531 : ℤ) * x 26 + (895 : ℤ) * x 27 + (1259 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank5_0201 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_146 x h
  have r6 := rank_158 x h
  have r7 := rank5_0949 x h
  linear_combination 5 * r0 + 6 * r1 + 37 * r2 + 8 * r3 + 69 * r4 + 5 * r5 + 15 * r6 + 37 * r7

theorem cut5_0894 (x : Coord) (h : Valid x) : (534223 : ℤ) ≤ (-401 : ℤ) * x 0 + (-277 : ℤ) * x 1 + (-171 : ℤ) * x 2 + (-47 : ℤ) * x 3 + (-22 : ℤ) * x 7 + (-36 : ℤ) * x 20 + (7 : ℤ) * x 21 + (62 : ℤ) * x 25 + (171 : ℤ) * x 26 + (295 : ℤ) * x 27 + (419 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0649 x h
  have r5 := rank5_0666 x h
  have r6 := rank_148 x h
  have r7 := rank_185 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 8 * r1 + 5 * r2 + 14 * r3 + 5 * r4 + 13 * r5 + 2 * r6 + 5 * r7 + 5 * r8

theorem cut5_0895 (x : Coord) (h : Valid x) : (1476710 : ℤ) ≤ (-1090 : ℤ) * x 0 + (-758 : ℤ) * x 1 + (-431 : ℤ) * x 2 + (-151 : ℤ) * x 3 + (-126 : ℤ) * x 7 + (-10 : ℤ) * x 20 + (-71 : ℤ) * x 21 + (192 : ℤ) * x 25 + (483 : ℤ) * x 26 + (815 : ℤ) * x 27 + (1147 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank5_0649 x h
  have r6 := rank_148 x h
  have r7 := rank_185 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 8 * r1 + 31 * r2 + 14 * r3 + 52 * r4 + 5 * r5 + 15 * r6 + 5 * r7 + 31 * r8

theorem cut5_0896 (x : Coord) (h : Valid x) : (1837640 : ℤ) ≤ (-1350 : ℤ) * x 0 + (-938 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-191 : ℤ) * x 3 + (-166 : ℤ) * x 7 + (-10 : ℤ) * x 8 + (-101 : ℤ) * x 21 + (242 : ℤ) * x 25 + (603 : ℤ) * x 26 + (1015 : ℤ) * x 27 + (1427 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank5_0649 x h
  have r6 := rank_148 x h
  have r7 := rank_185 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 8 * r1 + 41 * r2 + 14 * r3 + 72 * r4 + 5 * r5 + 15 * r6 + 5 * r7 + 41 * r8

theorem cut5_0897 (x : Coord) (h : Valid x) : (1270334 : ℤ) ≤ (-925 : ℤ) * x 0 + (-641 : ℤ) * x 1 + (-411 : ℤ) * x 2 + (-142 : ℤ) * x 3 + (-53 : ℤ) * x 7 + (-59 : ℤ) * x 20 + (-77 : ℤ) * x 21 + (223 : ℤ) * x 25 + (411 : ℤ) * x 26 + (695 : ℤ) * x 27 + (979 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0526 x h
  have r5 := rank5_0649 x h
  have r6 := rank_158 x h
  have r7 := rank_185 x h
  have r8 := rank_189 x h
  linear_combination 5 * r0 + 11 * r1 + 22 * r2 + 8 * r3 + 49 * r4 + 5 * r5 + 15 * r6 + 5 * r7 + 22 * r8

theorem cut5_0898 (x : Coord) (h : Valid x) : (1369315 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-5 : ℤ) * x 5 + (-124 : ℤ) * x 7 + (-69 : ℤ) * x 21 + (178 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0109 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0899 (x : Coord) (h : Valid x) : (1516280 : ℤ) ≤ (-1125 : ℤ) * x 0 + (-779 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (-42 : ℤ) * x 7 + (-98 : ℤ) * x 21 + (-35 : ℤ) * x 23 + (191 : ℤ) * x 25 + (504 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank5_0121 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_157 x h
  have r6 := rank5_0837 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 29 * r1 + 13 * r2 + 7 * r3 + 66 * r4 + 20 * r5 + 20 * r6 + 13 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
