/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case3Direct.Cuts02
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case3Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut3_54 (x : Coord) (h : Valid x) : (72321 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (5 : ℤ) * x 9 + (2 : ℤ) * x 11 + (1 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (36 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_113 x h
  have r2 := rank_124 x h
  have r3 := rank_165 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 3 * r3

theorem cut3_55 (x : Coord) (h : Valid x) : (247530000376 : ℤ) ≤ (-183333337 : ℤ) * x 0 + (-130000001 : ℤ) * x 1 + (-80000000 : ℤ) * x 2 + (-26666666 : ℤ) * x 3 + (-13333334 : ℤ) * x 7 + (16666667 : ℤ) * x 9 + (-10000000 : ℤ) * x 11 + (-16666667 : ℤ) * x 19 + (13333334 : ℤ) * x 21 + (36666666 : ℤ) * x 25 + (80000000 : ℤ) * x 26 + (130000001 : ℤ) * x 27 + (183333337 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_124 x h
  have r3 := rank_189 x h
  have r4 := singleton_08 x h
  have r5 := singleton_09 x h
  have r6 := singleton_10 x h
  have r7 := singleton_11 x h
  linear_combination 6666667 * r0 + 6666667 * r1 + 3333333 * r2 + 10000000 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7

theorem cut3_56 (x : Coord) (h : Valid x) : (251100000376 : ℤ) ≤ (-183333337 : ℤ) * x 0 + (-130000001 : ℤ) * x 1 + (-80000000 : ℤ) * x 2 + (-36666666 : ℤ) * x 3 + (-13333334 : ℤ) * x 7 + (16666667 : ℤ) * x 9 + (-10000000 : ℤ) * x 11 + (10000000 : ℤ) * x 17 + (-16666667 : ℤ) * x 19 + (13333334 : ℤ) * x 21 + (36666666 : ℤ) * x 25 + (80000000 : ℤ) * x 26 + (130000001 : ℤ) * x 27 + (183333337 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_124 x h
  have r3 := rank_192 x h
  have r4 := singleton_08 x h
  have r5 := singleton_09 x h
  have r6 := singleton_10 x h
  have r7 := singleton_11 x h
  linear_combination 6666667 * r0 + 6666667 * r1 + 3333333 * r2 + 10000000 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7

theorem cut3_57 (x : Coord) (h : Valid x) : (72321 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-2 : ℤ) * x 17 + (1 : ℤ) * x 19 + (6 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (36 : ℤ) * x 27 + (52 : ℤ) * x 28 := by
  have r0 := rank_100 x h
  have r1 := rank_113 x h
  have r2 := rank_124 x h
  have r3 := rank_165 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 3 * r3

theorem cut3_58 (x : Coord) (h : Valid x) : (148980608171 : ℤ) ≤ (-110303035 : ℤ) * x 0 + (-77878789 : ℤ) * x 1 + (-50303031 : ℤ) * x 2 + (-15151515 : ℤ) * x 3 + (-1818182 : ℤ) * x 7 + (-7272727 : ℤ) * x 9 + (10000000 : ℤ) * x 19 + (1818182 : ℤ) * x 21 + (15151515 : ℤ) * x 25 + (50303031 : ℤ) * x 26 + (75151516 : ℤ) * x 27 + (110303035 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_124 x h
  have r3 := rank_148 x h
  have r4 := rank_164 x h
  have r5 := singleton_01 x h
  have r6 := singleton_03 x h
  have r7 := singleton_09 x h
  have r8 := singleton_10 x h
  have r9 := singleton_17 x h
  have r10 := singleton_20 x h
  linear_combination 606061 * r0 + 4242424 * r1 + 7575758 * r2 + 2424242 * r3 + 2727273 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut3_59 (x : Coord) (h : Valid x) : (74958 : ℤ) ≤ (-55 : ℤ) * x 0 + (-39 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (5 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (6 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_113 x h
  have r2 := rank_124 x h
  have r3 := rank_173 x h
  have r4 := rank_192 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 1 * r3 + 2 * r4

theorem cut3_60 (x : Coord) (h : Valid x) : (251350372263 : ℤ) ≤ (-184230763 : ℤ) * x 0 + (-127307686 : ℤ) * x 1 + (-83846150 : ℤ) * x 2 + (-30384614 : ℤ) * x 3 + (-4615384 : ℤ) * x 7 + (-11538462 : ℤ) * x 9 + (10000000 : ℤ) * x 19 + (4615384 : ℤ) * x 21 + (31923076 : ℤ) * x 25 + (83846150 : ℤ) * x 26 + (127307686 : ℤ) * x 27 + (184230763 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_107 x h
  have r3 := rank_124 x h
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

theorem cut3_61 (x : Coord) (h : Valid x) : (74609 : ℤ) ≤ (-54 : ℤ) * x 0 + (-38 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-10 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (3 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (6 : ℤ) * x 21 + (10 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_113 x h
  have r2 := rank_124 x h
  have r3 := rank_171 x h
  have r4 := rank_192 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 1 * r3 + 2 * r4

theorem cut3_62 (x : Coord) (h : Valid x) : (706367142223 : ℤ) ≤ (-520000002 : ℤ) * x 0 + (-354285714 : ℤ) * x 1 + (-237142857 : ℤ) * x 2 + (-71428571 : ℤ) * x 3 + (-8571429 : ℤ) * x 7 + (-47142857 : ℤ) * x 9 + (10000000 : ℤ) * x 19 + (8571429 : ℤ) * x 21 + (82857142 : ℤ) * x 25 + (237142857 : ℤ) * x 26 + (367142857 : ℤ) * x 27 + (532857145 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_124 x h
  have r3 := rank_157 x h
  have r4 := rank_171 x h
  have r5 := singleton_03 x h
  have r6 := singleton_09 x h
  have r7 := singleton_10 x h
  have r8 := singleton_17 x h
  linear_combination 2857143 * r0 + 20000000 * r1 + 35714286 * r2 + 11428571 * r3 + 12857143 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8

theorem cut3_63 (x : Coord) (h : Valid x) : (72153 : ℤ) ≤ (-52 : ℤ) * x 0 + (-36 : ℤ) * x 1 + (-24 : ℤ) * x 2 + (-8 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (-1 : ℤ) * x 9 + (-5 : ℤ) * x 19 + (4 : ℤ) * x 21 + (8 : ℤ) * x 25 + (24 : ℤ) * x 26 + (39 : ℤ) * x 27 + (55 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_124 x h
  have r3 := rank_171 x h
  linear_combination 2 * r0 + 2 * r1 + 1 * r2 + 3 * r3

theorem cut3_64 (x : Coord) (h : Valid x) : (82447 : ℤ) ≤ (-60 : ℤ) * x 0 + (-42 : ℤ) * x 1 + (-27 : ℤ) * x 2 + (-11 : ℤ) * x 3 + (-4 : ℤ) * x 7 + (4 : ℤ) * x 21 + (11 : ℤ) * x 25 + (27 : ℤ) * x 26 + (42 : ℤ) * x 27 + (60 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_107 x h
  have r2 := rank_113 x h
  have r3 := rank_124 x h
  have r4 := rank_142 x h
  have r5 := rank_192 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 3 * r3 + 1 * r4 + 2 * r5

theorem cut3_65 (x : Coord) (h : Valid x) : (190300157275 : ℤ) ≤ (-145819669 : ℤ) * x 0 + (-103688521 : ℤ) * x 1 + (-61557375 : ℤ) * x 2 + (-19426229 : ℤ) * x 3 + (5942623 : ℤ) * x 7 + (-10000000 : ℤ) * x 21 + (25122950 : ℤ) * x 25 + (61557375 : ℤ) * x 26 + (103073767 : ℤ) * x 27 + (144795079 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_142 x h
  have r6 := rank_157 x h
  have r7 := rank_165 x h
  have r8 := rank_170 x h
  have r9 := rank_189 x h
  have r10 := singleton_03 x h
  have r11 := singleton_07 x h
  have r12 := singleton_12 x h
  have r13 := singleton_17 x h
  linear_combination 409836 * r0 + 1516393 * r1 + 3647541 * r2 + 1475410 * r3 + 7295082 * r4 + 409836 * r5 + 1639344 * r6 + 614754 * r7 + 409836 * r8 + 3647541 * r9 + 1 * r10 + 1 * r11 + 1 * r12 + 1 * r13

theorem cut3_66 (x : Coord) (h : Valid x) : (202202781031 : ℤ) ≤ (-149444455 : ℤ) * x 0 + (-103888892 : ℤ) * x 1 + (-58333334 : ℤ) * x 2 + (-24999998 : ℤ) * x 3 + (-18333335 : ℤ) * x 7 + (10000000 : ℤ) * x 21 + (25555554 : ℤ) * x 25 + (66111112 : ℤ) * x 26 + (103888892 : ℤ) * x 27 + (149444456 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  have r7 := rank_192 x h
  have r8 := singleton_03 x h
  have r9 := singleton_08 x h
  have r10 := singleton_09 x h
  have r11 := singleton_10 x h
  have r12 := singleton_11 x h
  have r13 := singleton_17 x h
  have r14 := singleton_18 x h
  linear_combination 555556 * r0 + 555556 * r1 + 5000000 * r2 + 1666667 * r3 + 7777778 * r4 + 2222222 * r5 + 555556 * r6 + 4444444 * r7 + 1 * r8 + 1 * r9 + 3 * r10 + 3 * r11 + 1 * r12 + 1 * r13 + 1 * r14

theorem cut3_67 (x : Coord) (h : Valid x) : (188670485089 : ℤ) ≤ (-138524587 : ℤ) * x 0 + (-96393439 : ℤ) * x 1 + (-61557375 : ℤ) * x 2 + (-19426229 : ℤ) * x 3 + (-9262295 : ℤ) * x 7 + (-10000000 : ℤ) * x 21 + (24508196 : ℤ) * x 25 + (61557375 : ℤ) * x 26 + (103688521 : ℤ) * x 27 + (145409833 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_157 x h
  have r8 := rank_170 x h
  have r9 := rank_189 x h
  have r10 := singleton_03 x h
  have r11 := singleton_07 x h
  have r12 := singleton_12 x h
  have r13 := singleton_17 x h
  linear_combination 409836 * r0 + 901639 * r1 + 4262295 * r2 + 1475410 * r3 + 7295082 * r4 + 409836 * r5 + 1229508 * r6 + 409836 * r7 + 409836 * r8 + 4262295 * r9 + 1 * r10 + 1 * r11 + 1 * r12 + 1 * r13

theorem cut3_68 (x : Coord) (h : Valid x) : (400119995569 : ℤ) ≤ (-298888886 : ℤ) * x 0 + (-207777775 : ℤ) * x 1 + (-116666665 : ℤ) * x 2 + (-41111111 : ℤ) * x 3 + (-35555556 : ℤ) * x 7 + (10000000 : ℤ) * x 21 + (51111111 : ℤ) * x 25 + (132222221 : ℤ) * x 26 + (207777775 : ℤ) * x 27 + (298888886 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  have r7 := singleton_03 x h
  have r8 := singleton_17 x h
  linear_combination 1111111 * r0 + 1111111 * r1 + 10000000 * r2 + 3333333 * r3 + 15555556 * r4 + 4444444 * r5 + 10000000 * r6 + 1 * r7 + 1 * r8

theorem cut3_69 (x : Coord) (h : Valid x) : (192382099740 : ℤ) ≤ (-141578946 : ℤ) * x 0 + (-98421050 : ℤ) * x 1 + (-62631577 : ℤ) * x 2 + (-19473683 : ℤ) * x 3 + (-9473684 : ℤ) * x 7 + (-10000000 : ℤ) * x 21 + (24210525 : ℤ) * x 25 + (62631577 : ℤ) * x 26 + (105789471 : ℤ) * x 27 + (148947367 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  have r7 := singleton_02 x h
  have r8 := singleton_09 x h
  have r9 := singleton_10 x h
  have r10 := singleton_19 x h
  linear_combination 526316 * r0 + 526316 * r1 + 4736842 * r2 + 1578947 * r3 + 7368421 * r4 + 2105263 * r5 + 4736842 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10

end LeapsInBounds.Proofs.Golomb586Case3Direct
