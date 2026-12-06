/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case3Direct.Cuts01
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case3Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut3_36 (x : Coord) (h : Valid x) : (72580 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-2 : ℤ) * x 17 + (1 : ℤ) * x 19 + (6 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (36 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_100 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_165 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 3 * r3

theorem cut3_37 (x : Coord) (h : Valid x) : (502498 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (16 : ℤ) * x 19 + (6 : ℤ) * x 21 + (58 : ℤ) * x 25 + (166 : ℤ) * x 26 + (257 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_157 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 14 * r1 + 25 * r2 + 8 * r3 + 9 * r4

theorem cut3_38 (x : Coord) (h : Valid x) : (715617142297 : ℤ) ≤ (-555714288 : ℤ) * x 0 + (-390000000 : ℤ) * x 1 + (-237142857 : ℤ) * x 2 + (-71428571 : ℤ) * x 3 + (62857143 : ℤ) * x 7 + (-47142857 : ℤ) * x 9 + (10000000 : ℤ) * x 19 + (8571429 : ℤ) * x 21 + (82857142 : ℤ) * x 25 + (237142857 : ℤ) * x 26 + (367142857 : ℤ) * x 27 + (532857145 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_157 x h
  have r4 := rank_171 x h
  have r5 := singleton_03 x h
  have r6 := singleton_09 x h
  have r7 := singleton_10 x h
  have r8 := singleton_17 x h
  linear_combination 2857143 * r0 + 20000000 * r1 + 35714286 * r2 + 11428571 * r3 + 12857143 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8

theorem cut3_39 (x : Coord) (h : Valid x) : (72412 : ℤ) ≤ (-53 : ℤ) * x 0 + (-37 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (-1 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_171 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 3 * r3

theorem cut3_40 (x : Coord) (h : Valid x) : (364086 : ℤ) ≤ (-269 : ℤ) * x 0 + (-187 : ℤ) * x 1 + (-119 : ℤ) * x 2 + (-46 : ℤ) * x 3 + (-18 : ℤ) * x 7 + (32 : ℤ) * x 21 + (46 : ℤ) * x 25 + (105 : ℤ) * x 26 + (187 : ℤ) * x 27 + (269 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_119 x h
  have r5 := rank_148 x h
  have r6 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 9 * r2 + 3 * r3 + 14 * r4 + 4 * r5 + 9 * r6

theorem cut3_41 (x : Coord) (h : Valid x) : (193364205061 : ℤ) ≤ (-148947367 : ℤ) * x 0 + (-105789471 : ℤ) * x 1 + (-62631577 : ℤ) * x 2 + (-19473683 : ℤ) * x 3 + (7368421 : ℤ) * x 7 + (-10000000 : ℤ) * x 21 + (24210525 : ℤ) * x 25 + (62631577 : ℤ) * x 26 + (105789471 : ℤ) * x 27 + (146842104 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_157 x h
  have r6 := rank_167 x h
  have r7 := rank_189 x h
  have r8 := singleton_02 x h
  have r9 := singleton_09 x h
  have r10 := singleton_10 x h
  have r11 := singleton_19 x h
  linear_combination 526316 * r0 + 2631579 * r1 + 2631579 * r2 + 1578947 * r3 + 7368421 * r4 + 2105263 * r5 + 2105263 * r6 + 2631579 * r7 + 1 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut3_42 (x : Coord) (h : Valid x) : (145278 : ℤ) ≤ (-110 : ℤ) * x 0 + (-78 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-9 : ℤ) * x 7 + (10 : ℤ) * x 9 + (11 : ℤ) * x 21 + (17 : ℤ) * x 25 + (46 : ℤ) * x 26 + (73 : ℤ) * x 27 + (105 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank_119 x h
  have r4 := rank_165 x h
  have r5 := rank_192 x h
  linear_combination 3 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 1 * r5

theorem cut3_43 (x : Coord) (h : Valid x) : (1520754 : ℤ) ≤ (-1125 : ℤ) * x 0 + (-779 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-186 : ℤ) * x 3 + (-62 : ℤ) * x 7 + (-20 : ℤ) * x 9 + (128 : ℤ) * x 21 + (206 : ℤ) * x 25 + (433 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_119 x h
  have r5 := rank_157 x h
  have r6 := rank_192 x h
  linear_combination 5 * r0 + 9 * r1 + 33 * r2 + 7 * r3 + 66 * r4 + 20 * r5 + 33 * r6

theorem cut3_44 (x : Coord) (h : Valid x) : (148010911147 : ℤ) ≤ (-110303035 : ℤ) * x 0 + (-77878789 : ℤ) * x 1 + (-50303031 : ℤ) * x 2 + (-15151515 : ℤ) * x 3 + (-1818182 : ℤ) * x 7 + (-7272727 : ℤ) * x 9 + (10000000 : ℤ) * x 19 + (9393940 : ℤ) * x 21 + (15151515 : ℤ) * x 25 + (42727273 : ℤ) * x 26 + (75151516 : ℤ) * x 27 + (110303035 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_119 x h
  have r3 := rank_148 x h
  have r4 := rank_164 x h
  have r5 := singleton_01 x h
  have r6 := singleton_03 x h
  have r7 := singleton_09 x h
  have r8 := singleton_10 x h
  have r9 := singleton_17 x h
  have r10 := singleton_20 x h
  linear_combination 606061 * r0 + 4242424 * r1 + 7575758 * r2 + 2424242 * r3 + 2727273 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_45 (x : Coord) (h : Valid x) : (74655 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-4 : ℤ) * x 19 + (7 : ℤ) * x 21 + (10 : ℤ) * x 25 + (23 : ℤ) * x 26 + (39 : ℤ) * x 27 + (54 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_113 x h
  have r2 := rank_119 x h
  have r3 := rank_167 x h
  have r4 := rank_192 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 1 * r3 + 2 * r4

theorem cut3_46 (x : Coord) (h : Valid x) : (216132996868 : ℤ) ≤ (-159666666 : ℤ) * x 0 + (-110333331 : ℤ) * x 1 + (-72666666 : ℤ) * x 2 + (-26333334 : ℤ) * x 3 + (-4000000 : ℤ) * x 7 + (-10000000 : ℤ) * x 9 + (10000000 : ℤ) * x 19 + (15666667 : ℤ) * x 21 + (26333334 : ℤ) * x 25 + (60999999 : ℤ) * x 26 + (110333331 : ℤ) * x 27 + (159666666 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_107 x h
  have r3 := rank_119 x h
  have r4 := rank_142 x h
  have r5 := rank_148 x h
  have r6 := rank_192 x h
  have r7 := singleton_00 x h
  have r8 := singleton_03 x h
  have r9 := singleton_07 x h
  have r10 := singleton_12 x h
  have r11 := singleton_17 x h
  have r12 := singleton_21 x h
  linear_combination 333333 * r0 + 2333333 * r1 + 3000000 * r2 + 11666667 * r3 + 3000000 * r4 + 1333333 * r5 + 3000000 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10 + 1 * r11 + 1 * r12

theorem cut3_47 (x : Coord) (h : Valid x) : (74830 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (7 : ℤ) * x 21 + (10 : ℤ) * x 25 + (23 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_113 x h
  have r2 := rank_119 x h
  have r3 := rank_173 x h
  have r4 := rank_192 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 1 * r3 + 2 * r4

theorem cut3_48 (x : Coord) (h : Valid x) : (717584285219 : ℤ) ≤ (-532857145 : ℤ) * x 0 + (-367142857 : ℤ) * x 1 + (-237142857 : ℤ) * x 2 + (-84285714 : ℤ) * x 3 + (-21428572 : ℤ) * x 7 + (-21428571 : ℤ) * x 9 + (10000000 : ℤ) * x 19 + (57142858 : ℤ) * x 21 + (95714285 : ℤ) * x 25 + (201428571 : ℤ) * x 26 + (367142857 : ℤ) * x 27 + (532857145 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_119 x h
  have r4 := rank_157 x h
  have r5 := rank_192 x h
  have r6 := singleton_03 x h
  have r7 := singleton_09 x h
  have r8 := singleton_10 x h
  have r9 := singleton_17 x h
  linear_combination 2857143 * r0 + 7142857 * r1 + 12857143 * r2 + 35714286 * r3 + 11428571 * r4 + 12857143 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut3_49 (x : Coord) (h : Valid x) : (489363326317 : ℤ) ≤ (-360000002 : ℤ) * x 0 + (-251111108 : ℤ) * x 1 + (-158888887 : ℤ) * x 2 + (-63333332 : ℤ) * x 3 + (-27777778 : ℤ) * x 7 + (5555555 : ℤ) * x 9 + (-10000000 : ℤ) * x 19 + (44444445 : ℤ) * x 21 + (67777776 : ℤ) * x 25 + (142222220 : ℤ) * x 26 + (251111108 : ℤ) * x 27 + (360000003 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank_119 x h
  have r4 := rank_157 x h
  have r5 := rank_192 x h
  have r6 := singleton_03 x h
  have r7 := singleton_07 x h
  have r8 := singleton_08 x h
  have r9 := singleton_09 x h
  have r10 := singleton_10 x h
  have r11 := singleton_11 x h
  have r12 := singleton_12 x h
  have r13 := singleton_16 x h
  have r14 := singleton_17 x h
  linear_combination 1111111 * r0 + 13333333 * r1 + 5555556 * r2 + 16666667 * r3 + 4444444 * r4 + 13333333 * r5 + 2 * r6 + 2 * r7 + 1 * r8 + 1 * r9 + 1 * r10 + 1 * r11 + 2 * r12 + 1 * r13 + 2 * r14

theorem cut3_50 (x : Coord) (h : Valid x) : (145534 : ℤ) ≤ (-110 : ℤ) * x 0 + (-78 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-17 : ℤ) * x 3 + (-9 : ℤ) * x 7 + (10 : ℤ) * x 9 + (9 : ℤ) * x 21 + (17 : ℤ) * x 25 + (48 : ℤ) * x 26 + (73 : ℤ) * x 27 + (105 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank_124 x h
  have r4 := rank_165 x h
  have r5 := rank_192 x h
  linear_combination 3 * r0 + 1 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 1 * r5

theorem cut3_51 (x : Coord) (h : Valid x) : (173102083568 : ℤ) ≤ (-126976739 : ℤ) * x 0 + (-86744181 : ℤ) * x 1 + (-58023253 : ℤ) * x 2 + (-17790697 : ℤ) * x 3 + (-3372093 : ℤ) * x 7 + (-10000000 : ℤ) * x 9 + (3372093 : ℤ) * x 21 + (20116278 : ℤ) * x 25 + (58023253 : ℤ) * x 26 + (90581390 : ℤ) * x 27 + (130813949 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_124 x h
  have r4 := rank_157 x h
  have r5 := rank_171 x h
  have r6 := singleton_03 x h
  have r7 := singleton_08 x h
  have r8 := singleton_11 x h
  have r9 := singleton_16 x h
  have r10 := singleton_17 x h
  linear_combination 581395 * r0 + 4883721 * r1 + 813953 * r2 + 7674419 * r3 + 2325581 * r4 + 3837209 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_52 (x : Coord) (h : Valid x) : (72153 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (5 : ℤ) * x 9 + (1 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (36 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_124 x h
  have r3 := rank_165 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 3 * r3

theorem cut3_53 (x : Coord) (h : Valid x) : (74783 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-4 : ℤ) * x 19 + (6 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (54 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_113 x h
  have r2 := rank_124 x h
  have r3 := rank_167 x h
  have r4 := rank_192 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 1 * r3 + 2 * r4

end LeapsInBounds.Proofs.Golomb586Case3Direct
