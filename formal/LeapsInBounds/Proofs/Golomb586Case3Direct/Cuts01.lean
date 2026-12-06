/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case3Direct.Cuts00
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case3Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut3_18 (x : Coord) (h : Valid x) : (357745711893 : ℤ) ≤ (-284285715 : ℤ) * x 0 + (-201428570 : ℤ) * x 1 + (-118571428 : ℤ) * x 2 + (-35714286 : ℤ) * x 3 + (21428572 : ℤ) * x 7 + (-10714287 : ℤ) * x 9 + (10000000 : ℤ) * x 11 + (23571429 : ℤ) * x 19 + (4285714 : ℤ) * x 21 + (35714286 : ℤ) * x 25 + (118571428 : ℤ) * x 26 + (177142856 : ℤ) * x 27 + (260000001 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_098 x h
  have r2 := rank_127 x h
  have r3 := rank_148 x h
  have r4 := rank_165 x h
  have r5 := singleton_00 x h
  have r6 := singleton_07 x h
  have r7 := singleton_08 x h
  have r8 := singleton_11 x h
  have r9 := singleton_12 x h
  have r10 := singleton_21 x h
  linear_combination 1428571 * r0 + 10000000 * r1 + 17857143 * r2 + 5714286 * r3 + 6428571 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_19 (x : Coord) (h : Valid x) : (566616671121 : ℤ) ≤ (-442222227 : ℤ) * x 0 + (-313333336 : ℤ) * x 1 + (-184444446 : ℤ) * x 2 + (-65555556 : ℤ) * x 3 + (48888889 : ℤ) * x 7 + (-16666667 : ℤ) * x 9 + (-10000000 : ℤ) * x 11 + (16666667 : ℤ) * x 19 + (16666667 : ℤ) * x 21 + (65555556 : ℤ) * x 25 + (184444446 : ℤ) * x 26 + (285555558 : ℤ) * x 27 + (414444449 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank_192 x h
  have r6 := singleton_08 x h
  have r7 := singleton_11 x h
  linear_combination 2222222 * r0 + 5555556 * r1 + 10000000 * r2 + 27777778 * r3 + 8888889 * r4 + 10000000 * r5 + 1 * r6 + 1 * r7

theorem cut3_20 (x : Coord) (h : Valid x) : (565776671121 : ℤ) ≤ (-442222227 : ℤ) * x 0 + (-313333336 : ℤ) * x 1 + (-184444446 : ℤ) * x 2 + (-65555556 : ℤ) * x 3 + (48888889 : ℤ) * x 7 + (-16666667 : ℤ) * x 9 + (-10000000 : ℤ) * x 11 + (10000000 : ℤ) * x 17 + (16666667 : ℤ) * x 19 + (6666667 : ℤ) * x 21 + (65555556 : ℤ) * x 25 + (184444446 : ℤ) * x 26 + (285555558 : ℤ) * x 27 + (414444449 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_148 x h
  have r4 := rank_192 x h
  have r5 := singleton_08 x h
  have r6 := singleton_11 x h
  linear_combination 2222222 * r0 + 15555556 * r1 + 27777778 * r2 + 8888889 * r3 + 10000000 * r4 + 1 * r5 + 1 * r6

theorem cut3_21 (x : Coord) (h : Valid x) : (358595711893 : ℤ) ≤ (-284285715 : ℤ) * x 0 + (-201428570 : ℤ) * x 1 + (-118571428 : ℤ) * x 2 + (-35714286 : ℤ) * x 3 + (21428572 : ℤ) * x 7 + (-10714287 : ℤ) * x 9 + (10000000 : ℤ) * x 11 + (-10000000 : ℤ) * x 17 + (23571429 : ℤ) * x 19 + (14285714 : ℤ) * x 21 + (35714286 : ℤ) * x 25 + (118571428 : ℤ) * x 26 + (177142856 : ℤ) * x 27 + (260000001 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_101 x h
  have r2 := rank_127 x h
  have r3 := rank_148 x h
  have r4 := rank_165 x h
  have r5 := singleton_00 x h
  have r6 := singleton_07 x h
  have r7 := singleton_08 x h
  have r8 := singleton_11 x h
  have r9 := singleton_12 x h
  have r10 := singleton_21 x h
  linear_combination 1428571 * r0 + 10000000 * r1 + 17857143 * r2 + 5714286 * r3 + 6428571 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_22 (x : Coord) (h : Valid x) : (254836910605 : ℤ) ≤ (-197692301 : ℤ) * x 0 + (-140769224 : ℤ) * x 1 + (-83846150 : ℤ) * x 2 + (-30384614 : ℤ) * x 3 + (22307692 : ℤ) * x 7 + (-11538462 : ℤ) * x 9 + (10000000 : ℤ) * x 19 + (4615384 : ℤ) * x 21 + (31923076 : ℤ) * x 25 + (83846150 : ℤ) * x 26 + (127307686 : ℤ) * x 27 + (184230763 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_107 x h
  have r3 := rank_127 x h
  have r4 := rank_142 x h
  have r5 := rank_157 x h
  have r6 := rank_192 x h
  have r7 := singleton_00 x h
  have r8 := singleton_07 x h
  have r9 := singleton_08 x h
  have r10 := singleton_11 x h
  have r11 := singleton_12 x h
  have r12 := singleton_21 x h
  linear_combination 384615 * r0 + 2692308 * r1 + 3461538 * r2 + 13461538 * r3 + 3461538 * r4 + 1538462 * r5 + 3461538 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10 + 1 * r11 + 1 * r12

theorem cut3_23 (x : Coord) (h : Valid x) : (731405713901 : ℤ) ≤ (-568571431 : ℤ) * x 0 + (-402857143 : ℤ) * x 1 + (-237142857 : ℤ) * x 2 + (-84285714 : ℤ) * x 3 + (50000000 : ℤ) * x 7 + (-21428571 : ℤ) * x 9 + (10000000 : ℤ) * x 19 + (21428572 : ℤ) * x 21 + (95714285 : ℤ) * x 25 + (237142857 : ℤ) * x 26 + (367142857 : ℤ) * x 27 + (532857145 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank_192 x h
  have r6 := singleton_03 x h
  have r7 := singleton_09 x h
  have r8 := singleton_10 x h
  have r9 := singleton_17 x h
  linear_combination 2857143 * r0 + 7142857 * r1 + 12857143 * r2 + 35714286 * r3 + 11428571 * r4 + 12857143 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut3_24 (x : Coord) (h : Valid x) : (74868 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (3 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (6 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_171 x h
  have r4 := rank_192 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 1 * r3 + 2 * r4

theorem cut3_25 (x : Coord) (h : Valid x) : (72580 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (5 : ℤ) * x 9 + (2 : ℤ) * x 11 + (1 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (36 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_165 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 3 * r3

theorem cut3_26 (x : Coord) (h : Valid x) : (248393333623 : ℤ) ≤ (-186666670 : ℤ) * x 0 + (-133333334 : ℤ) * x 1 + (-80000000 : ℤ) * x 2 + (-26666666 : ℤ) * x 3 + (-6666668 : ℤ) * x 7 + (16666667 : ℤ) * x 9 + (-10000000 : ℤ) * x 11 + (-16666667 : ℤ) * x 19 + (13333334 : ℤ) * x 21 + (36666666 : ℤ) * x 25 + (80000000 : ℤ) * x 26 + (130000001 : ℤ) * x 27 + (183333337 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_189 x h
  have r4 := singleton_08 x h
  have r5 := singleton_09 x h
  have r6 := singleton_10 x h
  have r7 := singleton_11 x h
  linear_combination 6666667 * r0 + 6666667 * r1 + 3333333 * r2 + 10000000 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7

theorem cut3_27 (x : Coord) (h : Valid x) : (252523333651 : ℤ) ≤ (-186666670 : ℤ) * x 0 + (-133333334 : ℤ) * x 1 + (-80000000 : ℤ) * x 2 + (-36666666 : ℤ) * x 3 + (-13333335 : ℤ) * x 7 + (16666667 : ℤ) * x 9 + (-3333333 : ℤ) * x 11 + (10000000 : ℤ) * x 17 + (-16666667 : ℤ) * x 19 + (13333334 : ℤ) * x 21 + (36666666 : ℤ) * x 25 + (80000000 : ℤ) * x 26 + (130000001 : ℤ) * x 27 + (183333337 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_192 x h
  have r4 := singleton_08 x h
  have r5 := singleton_09 x h
  have r6 := singleton_10 x h
  have r7 := singleton_11 x h
  linear_combination 6666667 * r0 + 6666667 * r1 + 3333333 * r2 + 10000000 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7

theorem cut3_28 (x : Coord) (h : Valid x) : (72750 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (5 : ℤ) * x 9 + (2 : ℤ) * x 11 + (-2 : ℤ) * x 17 + (1 : ℤ) * x 19 + (6 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (36 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_165 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 3 * r3

theorem cut3_29 (x : Coord) (h : Valid x) : (250733333651 : ℤ) ≤ (-186666670 : ℤ) * x 0 + (-133333334 : ℤ) * x 1 + (-80000000 : ℤ) * x 2 + (-36666666 : ℤ) * x 3 + (-13333335 : ℤ) * x 7 + (16666667 : ℤ) * x 9 + (-3333333 : ℤ) * x 11 + (10000000 : ℤ) * x 17 + (10000000 : ℤ) * x 18 + (-16666667 : ℤ) * x 19 + (13333334 : ℤ) * x 21 + (26666666 : ℤ) * x 25 + (80000000 : ℤ) * x 26 + (130000001 : ℤ) * x 27 + (183333337 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_181 x h
  have r4 := singleton_08 x h
  have r5 := singleton_09 x h
  have r6 := singleton_10 x h
  have r7 := singleton_11 x h
  linear_combination 6666667 * r0 + 6666667 * r1 + 3333333 * r2 + 10000000 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7

theorem cut3_30 (x : Coord) (h : Valid x) : (250733333651 : ℤ) ≤ (-186666670 : ℤ) * x 0 + (-133333334 : ℤ) * x 1 + (-80000000 : ℤ) * x 2 + (-36666666 : ℤ) * x 3 + (-13333335 : ℤ) * x 7 + (16666667 : ℤ) * x 9 + (6666667 : ℤ) * x 11 + (10000000 : ℤ) * x 17 + (-10000000 : ℤ) * x 18 + (-16666667 : ℤ) * x 19 + (13333334 : ℤ) * x 21 + (36666666 : ℤ) * x 25 + (80000000 : ℤ) * x 26 + (130000001 : ℤ) * x 27 + (183333337 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_188 x h
  have r4 := singleton_08 x h
  have r5 := singleton_09 x h
  have r6 := singleton_10 x h
  have r7 := singleton_11 x h
  linear_combination 6666667 * r0 + 6666667 * r1 + 3333333 * r2 + 10000000 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7

theorem cut3_31 (x : Coord) (h : Valid x) : (247183333651 : ℤ) ≤ (-186666670 : ℤ) * x 0 + (-133333334 : ℤ) * x 1 + (-80000000 : ℤ) * x 2 + (-36666666 : ℤ) * x 3 + (-13333335 : ℤ) * x 7 + (16666667 : ℤ) * x 9 + (10000000 : ℤ) * x 10 + (6666667 : ℤ) * x 11 + (-16666667 : ℤ) * x 19 + (13333334 : ℤ) * x 21 + (26666666 : ℤ) * x 25 + (80000000 : ℤ) * x 26 + (130000001 : ℤ) * x 27 + (183333337 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_174 x h
  have r4 := singleton_08 x h
  have r5 := singleton_09 x h
  have r6 := singleton_10 x h
  have r7 := singleton_11 x h
  linear_combination 6666667 * r0 + 6666667 * r1 + 3333333 * r2 + 10000000 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7

theorem cut3_32 (x : Coord) (h : Valid x) : (143218 : ℤ) ≤ (-112 : ℤ) * x 0 + (-80 : ℤ) * x 1 + (-48 : ℤ) * x 2 + (-16 : ℤ) * x 3 + (8 : ℤ) * x 7 + (-3 : ℤ) * x 9 + (-2 : ℤ) * x 10 + (4 : ℤ) * x 11 + (2 : ℤ) * x 18 + (9 : ℤ) * x 19 + (2 : ℤ) * x 21 + (16 : ℤ) * x 25 + (48 : ℤ) * x 26 + (70 : ℤ) * x 27 + (102 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_127 x h
  have r2 := rank_142 x h
  have r3 := rank_165 x h
  linear_combination 4 * r0 + 7 * r1 + 2 * r2 + 3 * r3

theorem cut3_33 (x : Coord) (h : Valid x) : (503496 : ℤ) ≤ (-398 : ℤ) * x 0 + (-282 : ℤ) * x 1 + (-166 : ℤ) * x 2 + (-50 : ℤ) * x 3 + (20 : ℤ) * x 7 + (-15 : ℤ) * x 9 + (2 : ℤ) * x 10 + (14 : ℤ) * x 11 + (8 : ℤ) * x 14 + (25 : ℤ) * x 19 + (6 : ℤ) * x 21 + (58 : ℤ) * x 25 + (166 : ℤ) * x 26 + (248 : ℤ) * x 27 + (364 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_098 x h
  have r2 := rank_127 x h
  have r3 := rank_159 x h
  have r4 := rank_165 x h
  linear_combination 2 * r0 + 14 * r1 + 25 * r2 + 8 * r3 + 9 * r4

theorem cut3_34 (x : Coord) (h : Valid x) : (72364 : ℤ) ≤ (-56 : ℤ) * x 0 + (-40 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (5 : ℤ) * x 9 + (2 : ℤ) * x 10 + (2 : ℤ) * x 11 + (-2 : ℤ) * x 14 + (1 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (36 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_112 x h
  have r2 := rank_127 x h
  have r3 := rank_165 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 3 * r3

theorem cut3_35 (x : Coord) (h : Valid x) : (251963333623 : ℤ) ≤ (-186666670 : ℤ) * x 0 + (-133333334 : ℤ) * x 1 + (-80000000 : ℤ) * x 2 + (-36666666 : ℤ) * x 3 + (-6666668 : ℤ) * x 7 + (16666667 : ℤ) * x 9 + (-10000000 : ℤ) * x 11 + (10000000 : ℤ) * x 17 + (-16666667 : ℤ) * x 19 + (13333334 : ℤ) * x 21 + (36666666 : ℤ) * x 25 + (80000000 : ℤ) * x 26 + (130000001 : ℤ) * x 27 + (183333337 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank_192 x h
  have r4 := singleton_08 x h
  have r5 := singleton_09 x h
  have r6 := singleton_10 x h
  have r7 := singleton_11 x h
  linear_combination 6666667 * r0 + 6666667 * r1 + 3333333 * r2 + 10000000 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7

end LeapsInBounds.Proofs.Golomb586Case3Direct
