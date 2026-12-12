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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank038
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank044
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank121
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank132
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1300 (x : Coord) (h : Valid x) : (1601833 : ℤ) ≤ (-1142 : ℤ) * x 0 + (-796 : ℤ) * x 1 + (-519 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-99 : ℤ) * x 4 + (-34 : ℤ) * x 7 + (-63 : ℤ) * x 21 + (231 : ℤ) * x 25 + (519 : ℤ) * x 26 + (865 : ℤ) * x 27 + (1211 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank5_0189 x h
  have r3 := rank5_0231 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_137 x h
  have r7 := rank_154 x h
  have r8 := rank5_0916 x h
  have r9 := rank_194 x h
  have r10 := rank5_1055 x h
  linear_combination 17 * r0 + 15 * r1 + 5 * r2 + 5 * r3 + 12 * r4 + 20 * r5 + 41 * r6 + 25 * r7 + 8 * r8 + 20 * r9 + 5 * r10

theorem cut5_1301 (x : Coord) (h : Valid x) : (1593253 : ℤ) ≤ (-1150 : ℤ) * x 0 + (-804 : ℤ) * x 1 + (-483 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-83 : ℤ) * x 4 + (-70 : ℤ) * x 7 + (-27 : ℤ) * x 21 + (231 : ℤ) * x 25 + (519 : ℤ) * x 26 + (865 : ℤ) * x 27 + (1175 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank5_0189 x h
  have r3 := rank5_0231 x h
  have r4 := rank_113 x h
  have r5 := rank5_0458 x h
  have r6 := rank_137 x h
  have r7 := rank_154 x h
  have r8 := rank5_0917 x h
  have r9 := rank_194 x h
  have r10 := rank5_1055 x h
  linear_combination 17 * r0 + 15 * r1 + 5 * r2 + 5 * r3 + 12 * r4 + 36 * r5 + 25 * r6 + 25 * r7 + 8 * r8 + 20 * r9 + 5 * r10

theorem cut5_1302 (x : Coord) (h : Valid x) : (2156552 : ℤ) ≤ (-1682 : ℤ) * x 0 + (-1186 : ℤ) * x 1 + (-701 : ℤ) * x 2 + (-244 : ℤ) * x 3 + (1 : ℤ) * x 7 + (140 : ℤ) * x 15 + (132 : ℤ) * x 21 + (205 : ℤ) * x 25 + (623 : ℤ) * x 26 + (1108 : ℤ) * x 27 + (1604 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank5_0146 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_121 x h
  have r6 := rank5_0593 x h
  have r7 := rank5_0671 x h
  have r8 := rank5_0881 x h
  have r9 := rank5_0898 x h
  have r10 := rank5_0961 x h
  linear_combination 18 * r0 + 35 * r1 + 15 * r2 + 3 * r3 + 27 * r4 + 67 * r5 + 11 * r6 + 22 * r7 + 18 * r8 + 21 * r9 + 11 * r10

theorem cut5_1303 (x : Coord) (h : Valid x) : (2164461 : ℤ) ≤ (-1682 : ℤ) * x 0 + (-1186 : ℤ) * x 1 + (-701 : ℤ) * x 2 + (-244 : ℤ) * x 3 + (1 : ℤ) * x 7 + (143 : ℤ) * x 15 + (65 : ℤ) * x 21 + (202 : ℤ) * x 25 + (690 : ℤ) * x 26 + (1108 : ℤ) * x 27 + (1604 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank5_0146 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank5_0593 x h
  have r6 := rank5_0671 x h
  have r7 := rank5_0881 x h
  have r8 := rank5_0898 x h
  have r9 := rank5_0899 x h
  have r10 := rank5_0961 x h
  linear_combination 18 * r0 + 35 * r1 + 18 * r2 + 27 * r3 + 67 * r4 + 11 * r5 + 22 * r6 + 18 * r7 + 21 * r8 + 3 * r9 + 8 * r10

theorem cut5_1304 (x : Coord) (h : Valid x) : (3713164 : ℤ) ≤ (-2830 : ℤ) * x 0 + (-2006 : ℤ) * x 1 + (-1182 : ℤ) * x 2 + (-408 : ℤ) * x 3 + (-212 : ℤ) * x 7 + (192 : ℤ) * x 8 + (212 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1182 : ℤ) * x 26 + (1937 : ℤ) * x 27 + (2707 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0289 x h
  have r5 := rank5_0593 x h
  have r6 := rank5_0623 x h
  have r7 := rank_192 x h
  have r8 := rank5_1055 x h
  linear_combination 18 * r0 + 21 * r1 + 73 * r2 + 81 * r3 + 23 * r4 + 69 * r5 + 54 * r6 + 50 * r7 + 23 * r8

theorem cut5_1305 (x : Coord) (h : Valid x) : (1657997 : ℤ) ≤ (-1213 : ℤ) * x 0 + (-843 : ℤ) * x 1 + (-544 : ℤ) * x 2 + (-185 : ℤ) * x 3 + (-148 : ℤ) * x 7 + (91 : ℤ) * x 16 + (11 : ℤ) * x 21 + (185 : ℤ) * x 25 + (544 : ℤ) * x 26 + (871 : ℤ) * x 27 + (1231 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0283 x h
  have r5 := rank_133 x h
  have r6 := rank5_0739 x h
  have r7 := rank5_0774 x h
  have r8 := rank5_0816 x h
  have r9 := rank5_0843 x h
  have r10 := rank5_0969 x h
  linear_combination 18 * r0 + 5 * r1 + 19 * r2 + 42 * r3 + 1 * r4 + 28 * r5 + 10 * r6 + 43 * r7 + 10 * r8 + 8 * r9 + 1 * r10

theorem cut5_1306 (x : Coord) (h : Valid x) : (1948309 : ℤ) ≤ (-1459 : ℤ) * x 0 + (-1011 : ℤ) * x 1 + (-618 : ℤ) * x 2 + (-196 : ℤ) * x 3 + (-144 : ℤ) * x 7 + (114 : ℤ) * x 15 + (-69 : ℤ) * x 21 + (195 : ℤ) * x 25 + (618 : ℤ) * x 26 + (1061 : ℤ) * x 27 + (1509 : ℤ) * x 28 := by
  have r0 := rank5_0062 x h
  have r1 := rank5_0132 x h
  have r2 := rank5_0145 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank5_0595 x h
  have r7 := rank5_0671 x h
  have r8 := rank5_0880 x h
  have r9 := rank5_0897 x h
  have r10 := rank5_0957 x h
  have r11 := rank5_0960 x h
  linear_combination 18 * r0 + 18 * r1 + 6 * r2 + 23 * r3 + 27 * r4 + 55 * r5 + 5 * r6 + 28 * r7 + 18 * r8 + 1 * r9 + 4 * r10 + 21 * r11

theorem cut5_1307 (x : Coord) (h : Valid x) : (9174703 : ℤ) ≤ (-6890 : ℤ) * x 0 + (-4794 : ℤ) * x 1 + (-2698 : ℤ) * x 2 + (-913 : ℤ) * x 3 + (-1004 : ℤ) * x 7 + (540 : ℤ) * x 14 + (-63 : ℤ) * x 21 + (913 : ℤ) * x 25 + (2979 : ℤ) * x 26 + (5045 : ℤ) * x 27 + (6885 : ℤ) * x 28 := by
  have r0 := rank5_0063 x h
  have r1 := rank_093 x h
  have r2 := rank5_0133 x h
  have r3 := rank5_0134 x h
  have r4 := rank5_0148 x h
  have r5 := rank_098 x h
  have r6 := rank5_0242 x h
  have r7 := rank5_0256 x h
  have r8 := rank_115 x h
  have r9 := rank5_0416 x h
  have r10 := rank5_0458 x h
  have r11 := rank5_0489 x h
  have r12 := rank_150 x h
  have r13 := rank_169 x h
  have r14 := rank_180 x h
  have r15 := rank5_0963 x h
  have r16 := rank5_1055 x h
  linear_combination 18 * r0 + 37 * r1 + 40 * r2 + 15 * r3 + 102 * r4 + 70 * r5 + 30 * r6 + 85 * r7 + 18 * r8 + 30 * r9 + 196 * r10 + 55 * r11 + 135 * r12 + 30 * r13 + 139 * r14 + 30 * r15 + 18 * r16

theorem cut5_1308 (x : Coord) (h : Valid x) : (3543541 : ℤ) ≤ (-2594 : ℤ) * x 0 + (-1796 : ℤ) * x 1 + (-1137 : ℤ) * x 2 + (-395 : ℤ) * x 3 + (-197 : ℤ) * x 7 + (-265 : ℤ) * x 21 + (183 : ℤ) * x 23 + (396 : ℤ) * x 25 + (1137 : ℤ) * x 26 + (1935 : ℤ) * x 27 + (2733 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0074 x h
  have r2 := rank5_0156 x h
  have r3 := rank5_0159 x h
  have r4 := rank_098 x h
  have r5 := rank_115 x h
  have r6 := rank5_0359 x h
  have r7 := rank_133 x h
  have r8 := rank_148 x h
  have r9 := rank5_0862 x h
  have r10 := rank_177 x h
  have r11 := rank_191 x h
  have r12 := rank_198 x h
  linear_combination 18 * r0 + 38 * r1 + 2 * r2 + 17 * r3 + 21 * r4 + 14 * r5 + 19 * r6 + 139 * r7 + 41 * r8 + 33 * r9 + 19 * r10 + 19 * r11 + 19 * r12

theorem cut5_1309 (x : Coord) (h : Valid x) : (4602827 : ℤ) ≤ (-3407 : ℤ) * x 0 + (-2375 : ℤ) * x 1 + (-1343 : ℤ) * x 2 + (-509 : ℤ) * x 3 + (-535 : ℤ) * x 7 + (283 : ℤ) * x 20 + (169 : ℤ) * x 21 + (547 : ℤ) * x 25 + (1494 : ℤ) * x 26 + (2322 : ℤ) * x 27 + (3354 : ℤ) * x 28 := by
  have r0 := rank5_0081 x h
  have r1 := rank5_0138 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0181 x h
  have r5 := rank_115 x h
  have r6 := rank5_0280 x h
  have r7 := rank5_0304 x h
  have r8 := rank_123 x h
  have r9 := rank5_0593 x h
  have r10 := rank_180 x h
  have r11 := rank_191 x h
  have r12 := rank5_0956 x h
  have r13 := rank5_0972 x h
  have r14 := rank5_0973 x h
  have r15 := rank5_1055 x h
  linear_combination 18 * r0 + 18 * r1 + 19 * r2 + 58 * r3 + 20 * r4 + 13 * r5 + 34 * r6 + 20 * r7 + 151 * r8 + 53 * r9 + 7 * r10 + 31 * r11 + 7 * r12 + 13 * r13 + 34 * r14 + 20 * r15

theorem cut5_1310 (x : Coord) (h : Valid x) : (3119760 : ℤ) ≤ (-2325 : ℤ) * x 0 + (-1609 : ℤ) * x 1 + (-999 : ℤ) * x 2 + (-286 : ℤ) * x 3 + (-86 : ℤ) * x 7 + (-252 : ℤ) * x 17 + (-5 : ℤ) * x 21 + (400 : ℤ) * x 25 + (1016 : ℤ) * x 26 + (1715 : ℤ) * x 27 + (2431 : ℤ) * x 28 := by
  have r0 := rank5_0091 x h
  have r1 := rank_100 x h
  have r2 := rank5_0213 x h
  have r3 := rank5_0299 x h
  have r4 := rank5_0310 x h
  have r5 := rank5_0429 x h
  have r6 := rank_133 x h
  have r7 := rank5_0637 x h
  have r8 := rank5_0639 x h
  have r9 := rank_144 x h
  have r10 := rank_157 x h
  have r11 := rank_196 x h
  have r12 := rank5_0947 x h
  have r13 := rank5_1009 x h
  have r14 := rank5_1061 x h
  linear_combination 18 * r0 + 46 * r1 + 39 * r2 + 36 * r3 + 3 * r4 + 3 * r5 + 97 * r6 + 9 * r7 + 26 * r8 + 6 * r9 + 3 * r10 + 32 * r11 + 23 * r12 + 14 * r13 + 3 * r14

theorem cut5_1311 (x : Coord) (h : Valid x) : (1962435 : ℤ) ≤ (-1525 : ℤ) * x 0 + (-1083 : ℤ) * x 1 + (-641 : ℤ) * x 2 + (-200 : ℤ) * x 3 + (127 : ℤ) * x 7 + (-90 : ℤ) * x 12 + (81 : ℤ) * x 21 + (239 : ℤ) * x 25 + (642 : ℤ) * x 26 + (1004 : ℤ) * x 27 + (1446 : ℤ) * x 28 := by
  have r0 := rank5_0094 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank_127 x h
  have r5 := rank5_0708 x h
  have r6 := rank5_0768 x h
  have r7 := rank5_0838 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0866 x h
  linear_combination 18 * r0 + 20 * r1 + 18 * r2 + 14 * r3 + 79 * r4 + 21 * r5 + 1 * r6 + 14 * r7 + 18 * r8 + 18 * r9

theorem cut5_1312 (x : Coord) (h : Valid x) : (997703 : ℤ) ≤ (-778 : ℤ) * x 0 + (-550 : ℤ) * x 1 + (-322 : ℤ) * x 2 + (-101 : ℤ) * x 3 + (-52 : ℤ) * x 5 + (91 : ℤ) * x 7 + (22 : ℤ) * x 21 + (132 : ℤ) * x 25 + (322 : ℤ) * x 26 + (504 : ℤ) * x 27 + (732 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank5_0837 x h
  have r6 := rank5_0840 x h
  have r7 := rank5_0952 x h
  linear_combination 18 * r0 + 11 * r1 + 3 * r2 + 46 * r3 + 13 * r4 + 13 * r5 + 3 * r6 + 7 * r7

theorem cut5_1313 (x : Coord) (h : Valid x) : (13477111 : ℤ) ≤ (-9932 : ℤ) * x 0 + (-6944 : ℤ) * x 1 + (-3956 : ℤ) * x 2 + (-1055 : ℤ) * x 3 + (-391 : ℤ) * x 7 + (-1668 : ℤ) * x 8 + (805 : ℤ) * x 21 + (1632 : ℤ) * x 25 + (4395 : ℤ) * x 26 + (7182 : ℤ) * x 27 + (9932 : ℤ) * x 28 := by
  have r0 := rank5_0097 x h
  have r1 := rank5_0099 x h
  have r2 := rank5_0156 x h
  have r3 := rank5_0174 x h
  have r4 := rank_113 x h
  have r5 := rank5_0292 x h
  have r6 := rank5_0569 x h
  have r7 := rank5_0571 x h
  have r8 := rank5_0581 x h
  have r9 := rank5_0590 x h
  have r10 := rank5_0616 x h
  have r11 := rank_191 x h
  have r12 := rank5_0984 x h
  have r13 := rank5_1055 x h
  linear_combination 18 * r0 + 51 * r1 + 189 * r2 + 120 * r3 + 307 * r4 + 87 * r5 + 7 * r6 + 44 * r7 + 76 * r8 + 74 * r9 + 238 * r10 + 69 * r11 + 87 * r12 + 127 * r13

theorem cut5_1314 (x : Coord) (h : Valid x) : (992081 : ℤ) ≤ (-717 : ℤ) * x 0 + (-499 : ℤ) * x 1 + (-318 : ℤ) * x 2 + (-109 : ℤ) * x 3 + (-77 : ℤ) * x 7 + (-74 : ℤ) * x 19 + (64 : ℤ) * x 21 + (113 : ℤ) * x 25 + (327 : ℤ) * x 26 + (536 : ℤ) * x 27 + (754 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank5_0198 x h
  have r4 := rank_113 x h
  have r5 := rank_123 x h
  have r6 := rank_171 x h
  have r7 := rank5_0871 x h
  have r8 := rank_191 x h
  have r9 := rank5_1055 x h
  linear_combination 18 * r0 + 4 * r1 + 4 * r2 + 1 * r3 + 31 * r4 + 9 * r5 + 33 * r6 + 4 * r7 + 4 * r8 + 1 * r9

theorem cut5_1315 (x : Coord) (h : Valid x) : (882217 : ℤ) ≤ (-679 : ℤ) * x 0 + (-485 : ℤ) * x 1 + (-296 : ℤ) * x 2 + (-102 : ℤ) * x 3 + (42 : ℤ) * x 7 + (21 : ℤ) * x 21 + (49 : ℤ) * x 24 + (102 : ℤ) * x 25 + (291 : ℤ) * x 26 + (434 : ℤ) * x 27 + (623 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_099 x h
  have r2 := rank5_0246 x h
  have r3 := rank_113 x h
  have r4 := rank5_0453 x h
  have r5 := rank_146 x h
  have r6 := rank_165 x h
  have r7 := rank5_0950 x h
  linear_combination 18 * r0 + 5 * r1 + 5 * r2 + 3 * r3 + 34 * r4 + 10 * r5 + 17 * r6 + 5 * r7

theorem cut5_1316 (x : Coord) (h : Valid x) : (882076 : ℤ) ≤ (-679 : ℤ) * x 0 + (-485 : ℤ) * x 1 + (-296 : ℤ) * x 2 + (-102 : ℤ) * x 3 + (42 : ℤ) * x 7 + (21 : ℤ) * x 21 + (52 : ℤ) * x 24 + (102 : ℤ) * x 25 + (291 : ℤ) * x 26 + (434 : ℤ) * x 27 + (620 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_099 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0327 x h
  have r4 := rank5_0453 x h
  have r5 := rank5_0622 x h
  have r6 := rank_146 x h
  have r7 := rank_165 x h
  have r8 := rank5_0950 x h
  linear_combination 18 * r0 + 5 * r1 + 5 * r2 + 3 * r3 + 34 * r4 + 3 * r5 + 7 * r6 + 17 * r7 + 5 * r8

theorem cut5_1317 (x : Coord) (h : Valid x) : (881836 : ℤ) ≤ (-679 : ℤ) * x 0 + (-485 : ℤ) * x 1 + (-296 : ℤ) * x 2 + (-102 : ℤ) * x 3 + (42 : ℤ) * x 7 + (21 : ℤ) * x 21 + (57 : ℤ) * x 24 + (102 : ℤ) * x 25 + (291 : ℤ) * x 26 + (434 : ℤ) * x 27 + (615 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_099 x h
  have r2 := rank5_0251 x h
  have r3 := rank5_0327 x h
  have r4 := rank5_0453 x h
  have r5 := rank5_0622 x h
  have r6 := rank_146 x h
  have r7 := rank_165 x h
  have r8 := rank5_0950 x h
  linear_combination 18 * r0 + 5 * r1 + 5 * r2 + 3 * r3 + 34 * r4 + 8 * r5 + 2 * r6 + 17 * r7 + 5 * r8

theorem cut5_1318 (x : Coord) (h : Valid x) : (2644265 : ℤ) ≤ (-2030 : ℤ) * x 0 + (-1450 : ℤ) * x 1 + (-870 : ℤ) * x 2 + (-290 : ℤ) * x 3 + (-2 : ℤ) * x 7 + (134 : ℤ) * x 20 + (212 : ℤ) * x 21 + (290 : ℤ) * x 25 + (761 : ℤ) * x 26 + (1341 : ℤ) * x 27 + (1904 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_102 x h
  have r3 := rank5_0197 x h
  have r4 := rank5_0246 x h
  have r5 := rank_113 x h
  have r6 := rank_121 x h
  have r7 := rank5_0558 x h
  have r8 := rank5_0563 x h
  have r9 := rank_180 x h
  have r10 := rank5_1055 x h
  linear_combination 18 * r0 + 12 * r1 + 17 * r2 + 17 * r3 + 17 * r4 + 37 * r5 + 70 * r6 + 17 * r7 + 22 * r8 + 46 * r9 + 17 * r10

theorem cut5_1319 (x : Coord) (h : Valid x) : (2528963 : ℤ) ≤ (-2268 : ℤ) * x 0 + (-1530 : ℤ) * x 1 + (-792 : ℤ) * x 2 + (-80 : ℤ) * x 3 + (360 : ℤ) * x 4 + (-52 : ℤ) * x 7 + (77 : ℤ) * x 21 + (54 : ℤ) * x 25 + (747 : ℤ) * x 26 + (1392 : ℤ) * x 27 + (2092 : ℤ) * x 28 := by
  have r0 := rank5_0009 x h
  have r1 := rank5_0010 x h
  have r2 := rank5_0070 x h
  have r3 := rank_097 x h
  have r4 := rank_098 x h
  have r5 := rank_099 x h
  have r6 := rank5_0246 x h
  have r7 := rank5_0327 x h
  have r8 := rank5_0453 x h
  have r9 := rank5_0600 x h
  have r10 := rank5_0622 x h
  have r11 := rank_165 x h
  have r12 := rank5_0893 x h
  linear_combination 19 * r0 + 26 * r1 + 45 * r2 + 42 * r3 + 19 * r4 + 7 * r5 + 7 * r6 + 54 * r7 + 48 * r8 + 21 * r9 + 31 * r10 + 24 * r11 + 26 * r12


end LeapsInBounds.Proofs.Golomb586Case5Direct
