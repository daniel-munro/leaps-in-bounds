/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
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
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case3Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem singleton_00 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 4 := by
  have ht := h.strict 0 4 (by decide)
  omega

theorem singleton_01 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 5 := by
  have ht := h.strict 0 5 (by decide)
  omega

theorem singleton_02 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 6 := by
  have ht := h.strict 0 6 (by decide)
  omega

theorem singleton_03 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 8 := by
  have ht := h.strict 0 8 (by decide)
  omega

theorem singleton_04 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 19 := by
  have ht := h.strict 0 19 (by decide)
  omega

theorem singleton_05 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 20 := by
  have ht := h.strict 0 20 (by decide)
  omega

theorem singleton_06 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 21 := by
  have ht := h.strict 0 21 (by decide)
  omega

theorem singleton_07 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 22 := by
  have ht := h.strict 0 22 (by decide)
  omega

theorem singleton_08 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 23 := by
  have ht := h.strict 0 23 (by decide)
  omega

theorem singleton_09 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 24 := by
  have ht := h.strict 0 24 (by decide)
  omega

theorem singleton_10 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 4 + (1 : ℤ) * x 28 := by
  have ht := h.strict 4 28 (by decide)
  omega

theorem singleton_11 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 5 + (1 : ℤ) * x 28 := by
  have ht := h.strict 5 28 (by decide)
  omega

theorem singleton_12 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 6 + (1 : ℤ) * x 28 := by
  have ht := h.strict 6 28 (by decide)
  omega

theorem singleton_13 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 7 + (1 : ℤ) * x 28 := by
  have ht := h.strict 7 28 (by decide)
  omega

theorem singleton_14 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 8 + (1 : ℤ) * x 28 := by
  have ht := h.strict 8 28 (by decide)
  omega

theorem singleton_15 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 9 + (1 : ℤ) * x 28 := by
  have ht := h.strict 9 28 (by decide)
  omega

theorem singleton_16 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 19 + (1 : ℤ) * x 28 := by
  have ht := h.strict 19 28 (by decide)
  omega

theorem singleton_17 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 20 + (1 : ℤ) * x 28 := by
  have ht := h.strict 20 28 (by decide)
  omega

theorem singleton_18 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 21 + (1 : ℤ) * x 28 := by
  have ht := h.strict 21 28 (by decide)
  omega

theorem singleton_19 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 22 + (1 : ℤ) * x 28 := by
  have ht := h.strict 22 28 (by decide)
  omega

theorem singleton_20 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 23 + (1 : ℤ) * x 28 := by
  have ht := h.strict 23 28 (by decide)
  omega

theorem singleton_21 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 24 + (1 : ℤ) * x 28 := by
  have ht := h.strict 24 28 (by decide)
  omega

theorem cut3_0 (x : Coord) (h : Valid x) : (190896836617 : ℤ) ≤ (-148947367 : ℤ) * x 0 + (-105789471 : ℤ) * x 1 + (-62631577 : ℤ) * x 2 + (-19473683 : ℤ) * x 3 + (10000000 : ℤ) * x 7 + (21578946 : ℤ) * x 25 + (62631577 : ℤ) * x 26 + (103157892 : ℤ) * x 27 + (139473683 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_131 x h
  have r5 := rank_157 x h
  have r6 := rank_167 x h
  have r7 := rank_173 x h
  have r8 := singleton_02 x h
  have r9 := singleton_09 x h
  have r10 := singleton_10 x h
  have r11 := singleton_19 x h
  linear_combination 526316 * r0 + 5263158 * r1 + 1578947 * r2 + 2631579 * r3 + 4736842 * r4 + 2105263 * r5 + 2105263 * r6 + 2631579 * r7 + 1 * r8 + 1 * r9 + 1 * r10 + 1 * r11

theorem cut3_1 (x : Coord) (h : Valid x) : (131581622462 : ℤ) ≤ (-97818174 : ℤ) * x 0 + (-67999992 : ℤ) * x 1 + (-39818178 : ℤ) * x 2 + (-13454545 : ℤ) * x 3 + (-10000000 : ℤ) * x 7 + (16727272 : ℤ) * x 25 + (43272723 : ℤ) * x 26 + (69636356 : ℤ) * x 27 + (99454538 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_133 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := singleton_00 x h
  have r9 := singleton_03 x h
  have r10 := singleton_06 x h
  have r11 := singleton_07 x h
  have r12 := singleton_12 x h
  have r13 := singleton_13 x h
  have r14 := singleton_17 x h
  have r15 := singleton_21 x h
  linear_combination 363636 * r0 + 363636 * r1 + 3272727 * r2 + 1090909 * r3 + 3454545 * r4 + 1636364 * r5 + 1454545 * r6 + 3272727 * r7 + 1 * r8 + 1 * r9 + 1 * r10 + 1 * r11 + 1 * r12 + 1 * r13 + 1 * r14 + 1 * r15

theorem cut3_2 (x : Coord) (h : Valid x) : (1453652 : ℤ) ≤ (-1129 : ℤ) * x 0 + (-803 : ℤ) * x 1 + (-477 : ℤ) * x 2 + (-151 : ℤ) * x 3 + (47 : ℤ) * x 7 + (25 : ℤ) * x 9 + (163 : ℤ) * x 25 + (477 : ℤ) * x 26 + (803 : ℤ) * x 27 + (1045 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_131 x h
  have r4 := rank_157 x h
  have r5 := rank_167 x h
  have r6 := rank_173 x h
  linear_combination 3 * r0 + 40 * r1 + 19 * r2 + 47 * r3 + 12 * r4 + 37 * r5 + 5 * r6

theorem cut3_3 (x : Coord) (h : Valid x) : (1521088 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-20 : ℤ) * x 9 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (808 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_131 x h
  have r5 := rank_157 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 37 * r3 + 29 * r4 + 20 * r5 + 33 * r6

theorem cut3_4 (x : Coord) (h : Valid x) : (503284 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (44 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (16 : ℤ) * x 19 + (58 : ℤ) * x 25 + (166 : ℤ) * x 26 + (263 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_131 x h
  have r4 := rank_157 x h
  have r5 := rank_167 x h
  linear_combination 2 * r0 + 14 * r1 + 19 * r2 + 6 * r3 + 8 * r4 + 9 * r5

theorem cut3_5 (x : Coord) (h : Valid x) : (394628913209 : ℤ) ≤ (-305135137 : ℤ) * x 0 + (-217027025 : ℤ) * x 1 + (-128918917 : ℤ) * x 2 + (-40810809 : ℤ) * x 3 + (12702703 : ℤ) * x 7 + (6756756 : ℤ) * x 9 + (-10000000 : ℤ) * x 19 + (44054052 : ℤ) * x 25 + (128918917 : ℤ) * x 26 + (217027025 : ℤ) * x 27 + (292432435 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_131 x h
  have r4 := rank_157 x h
  have r5 := rank_173 x h
  have r6 := singleton_03 x h
  have r7 := singleton_08 x h
  have r8 := singleton_09 x h
  have r9 := singleton_10 x h
  have r10 := singleton_11 x h
  have r11 := singleton_16 x h
  have r12 := singleton_17 x h
  linear_combination 810811 * r0 + 10810811 * r1 + 5135135 * r2 + 12702703 * r3 + 3243243 * r4 + 11351351 * r5 + 1 * r6 + 1 * r7 + 2 * r8 + 2 * r9 + 1 * r10 + 1 * r11 + 1 * r12

theorem cut3_6 (x : Coord) (h : Valid x) : (837496663611 : ℤ) ≤ (-663333333 : ℤ) * x 0 + (-469999998 : ℤ) * x 1 + (-276666666 : ℤ) * x 2 + (-83333334 : ℤ) * x 3 + (73333334 : ℤ) * x 7 + (-25000000 : ℤ) * x 9 + (26666667 : ℤ) * x 19 + (10000000 : ℤ) * x 21 + (96666667 : ℤ) * x 25 + (276666666 : ℤ) * x 26 + (428333331 : ℤ) * x 27 + (606666666 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_157 x h
  have r4 := rank_167 x h
  have r5 := singleton_00 x h
  have r6 := singleton_03 x h
  have r7 := singleton_07 x h
  have r8 := singleton_12 x h
  have r9 := singleton_17 x h
  have r10 := singleton_21 x h
  linear_combination 3333333 * r0 + 23333333 * r1 + 41666667 * r2 + 13333333 * r3 + 15000000 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_7 (x : Coord) (h : Valid x) : (266196313014 : ℤ) ≤ (-209473687 : ℤ) * x 0 + (-148421052 : ℤ) * x 1 + (-87368420 : ℤ) * x 2 + (-26315788 : ℤ) * x 3 + (23157895 : ℤ) * x 7 + (-7894737 : ℤ) * x 9 + (8421053 : ℤ) * x 19 + (-10000000 : ℤ) * x 21 + (30526314 : ℤ) * x 25 + (87368420 : ℤ) * x 26 + (148421052 : ℤ) * x 27 + (191578950 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_131 x h
  have r3 := rank_157 x h
  have r4 := rank_167 x h
  have r5 := singleton_03 x h
  have r6 := singleton_09 x h
  have r7 := singleton_10 x h
  have r8 := singleton_17 x h
  linear_combination 1052632 * r0 + 7368421 * r1 + 13157895 * r2 + 4210526 * r3 + 4736842 * r4 + 1 * r5 + 2 * r6 + 2 * r7 + 1 * r8

theorem cut3_8 (x : Coord) (h : Valid x) : (359767140435 : ℤ) ≤ (-284285715 : ℤ) * x 0 + (-201428570 : ℤ) * x 1 + (-118571428 : ℤ) * x 2 + (-35714286 : ℤ) * x 3 + (21428572 : ℤ) * x 7 + (-10714287 : ℤ) * x 9 + (10000000 : ℤ) * x 11 + (11428572 : ℤ) * x 19 + (4285714 : ℤ) * x 21 + (41428572 : ℤ) * x 25 + (118571428 : ℤ) * x 26 + (183571427 : ℤ) * x 27 + (260000001 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_098 x h
  have r2 := rank_127 x h
  have r3 := rank_157 x h
  have r4 := rank_167 x h
  have r5 := singleton_00 x h
  have r6 := singleton_07 x h
  have r7 := singleton_08 x h
  have r8 := singleton_11 x h
  have r9 := singleton_12 x h
  have r10 := singleton_21 x h
  linear_combination 1428571 * r0 + 10000000 * r1 + 17857143 * r2 + 5714286 * r3 + 6428571 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_9 (x : Coord) (h : Valid x) : (563611115583 : ℤ) ≤ (-442222227 : ℤ) * x 0 + (-313333336 : ℤ) * x 1 + (-184444446 : ℤ) * x 2 + (-55555556 : ℤ) * x 3 + (48888889 : ℤ) * x 7 + (-16666667 : ℤ) * x 9 + (-10000000 : ℤ) * x 11 + (7777778 : ℤ) * x 19 + (6666667 : ℤ) * x 21 + (74444445 : ℤ) * x 25 + (184444446 : ℤ) * x 26 + (285555558 : ℤ) * x 27 + (414444449 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_157 x h
  have r4 := rank_189 x h
  have r5 := singleton_08 x h
  have r6 := singleton_11 x h
  linear_combination 2222222 * r0 + 15555556 * r1 + 27777778 * r2 + 8888889 * r3 + 10000000 * r4 + 1 * r5 + 1 * r6

theorem cut3_10 (x : Coord) (h : Valid x) : (567181115583 : ℤ) ≤ (-442222227 : ℤ) * x 0 + (-313333336 : ℤ) * x 1 + (-184444446 : ℤ) * x 2 + (-65555556 : ℤ) * x 3 + (48888889 : ℤ) * x 7 + (-16666667 : ℤ) * x 9 + (-10000000 : ℤ) * x 11 + (10000000 : ℤ) * x 17 + (7777778 : ℤ) * x 19 + (6666667 : ℤ) * x 21 + (74444445 : ℤ) * x 25 + (184444446 : ℤ) * x 26 + (285555558 : ℤ) * x 27 + (414444449 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_157 x h
  have r4 := rank_192 x h
  have r5 := singleton_08 x h
  have r6 := singleton_11 x h
  linear_combination 2222222 * r0 + 15555556 * r1 + 27777778 * r2 + 8888889 * r3 + 10000000 * r4 + 1 * r5 + 1 * r6

theorem cut3_11 (x : Coord) (h : Valid x) : (360617140435 : ℤ) ≤ (-284285715 : ℤ) * x 0 + (-201428570 : ℤ) * x 1 + (-118571428 : ℤ) * x 2 + (-35714286 : ℤ) * x 3 + (21428572 : ℤ) * x 7 + (-10714287 : ℤ) * x 9 + (10000000 : ℤ) * x 11 + (-10000000 : ℤ) * x 17 + (11428572 : ℤ) * x 19 + (14285714 : ℤ) * x 21 + (41428572 : ℤ) * x 25 + (118571428 : ℤ) * x 26 + (183571427 : ℤ) * x 27 + (260000001 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_101 x h
  have r2 := rank_127 x h
  have r3 := rank_157 x h
  have r4 := rank_167 x h
  have r5 := singleton_00 x h
  have r6 := singleton_07 x h
  have r7 := singleton_08 x h
  have r8 := singleton_11 x h
  have r9 := singleton_12 x h
  have r10 := singleton_21 x h
  linear_combination 1428571 * r0 + 10000000 * r1 + 17857143 * r2 + 5714286 * r3 + 6428571 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_12 (x : Coord) (h : Valid x) : (261371442148 : ℤ) ≤ (-202142873 : ℤ) * x 0 + (-143571436 : ℤ) * x 1 + (-85000004 : ℤ) * x 2 + (-30000001 : ℤ) * x 3 + (9999999 : ℤ) * x 7 + (10000000 : ℤ) * x 21 + (32857144 : ℤ) * x 25 + (85000004 : ℤ) * x 26 + (133571436 : ℤ) * x 27 + (189285731 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_157 x h
  have r6 := rank_167 x h
  have r7 := rank_192 x h
  have r8 := singleton_02 x h
  have r9 := singleton_04 x h
  have r10 := singleton_05 x h
  have r11 := singleton_09 x h
  have r12 := singleton_10 x h
  have r13 := singleton_14 x h
  have r14 := singleton_15 x h
  have r15 := singleton_18 x h
  have r16 := singleton_19 x h
  linear_combination 714286 * r0 + 3571429 * r1 + 3571429 * r2 + 2142857 * r3 + 10000000 * r4 + 2857143 * r5 + 2857143 * r6 + 3571429 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11 + 1 * r12 + 1 * r13 + 1 * r14 + 1 * r15 + 2 * r16

theorem cut3_13 (x : Coord) (h : Valid x) : (192214205038 : ℤ) ≤ (-148947367 : ℤ) * x 0 + (-105789471 : ℤ) * x 1 + (-62631577 : ℤ) * x 2 + (-19473683 : ℤ) * x 3 + (10000000 : ℤ) * x 7 + (-10000000 : ℤ) * x 21 + (21578946 : ℤ) * x 25 + (62631577 : ℤ) * x 26 + (105789471 : ℤ) * x 27 + (146842104 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_157 x h
  have r5 := rank_167 x h
  have r6 := rank_173 x h
  have r7 := singleton_02 x h
  have r8 := singleton_09 x h
  have r9 := singleton_10 x h
  have r10 := singleton_19 x h
  linear_combination 526316 * r0 + 5263158 * r1 + 1578947 * r2 + 7368421 * r3 + 2105263 * r4 + 2105263 * r5 + 2631579 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_14 (x : Coord) (h : Valid x) : (72586 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (37 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_165 x h
  have r4 := rank_167 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 2 * r3 + 1 * r4

theorem cut3_15 (x : Coord) (h : Valid x) : (175089758089 : ℤ) ≤ (-134651158 : ℤ) * x 0 + (-94418600 : ℤ) * x 1 + (-58023253 : ℤ) * x 2 + (-17790697 : ℤ) * x 3 + (11976745 : ℤ) * x 7 + (-10000000 : ℤ) * x 9 + (3372093 : ℤ) * x 21 + (20116278 : ℤ) * x 25 + (58023253 : ℤ) * x 26 + (90581390 : ℤ) * x 27 + (130813949 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank_171 x h
  have r6 := singleton_03 x h
  have r7 := singleton_08 x h
  have r8 := singleton_11 x h
  have r9 := singleton_16 x h
  have r10 := singleton_17 x h
  linear_combination 581395 * r0 + 4883721 * r1 + 813953 * r2 + 7674419 * r3 + 2325581 * r4 + 3837209 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_16 (x : Coord) (h : Valid x) : (151414547722 : ℤ) ≤ (-120606066 : ℤ) * x 0 + (-85454547 : ℤ) * x 1 + (-50303031 : ℤ) * x 2 + (-15151515 : ℤ) * x 3 + (13333334 : ℤ) * x 7 + (-4545454 : ℤ) * x 9 + (10000000 : ℤ) * x 19 + (1818182 : ℤ) * x 21 + (15151515 : ℤ) * x 25 + (50303031 : ℤ) * x 26 + (75151516 : ℤ) * x 27 + (110303035 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_148 x h
  have r4 := rank_165 x h
  have r5 := singleton_01 x h
  have r6 := singleton_03 x h
  have r7 := singleton_09 x h
  have r8 := singleton_10 x h
  have r9 := singleton_17 x h
  have r10 := singleton_20 x h
  linear_combination 606061 * r0 + 4242424 * r1 + 7575758 * r2 + 2424242 * r3 + 2727273 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_17 (x : Coord) (h : Valid x) : (73459 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_173 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 3 * r3

end LeapsInBounds.Proofs.Golomb586Case3Direct
