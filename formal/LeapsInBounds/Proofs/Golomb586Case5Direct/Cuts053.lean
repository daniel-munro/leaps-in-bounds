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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank047
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank090
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank116
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank125
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank129
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1060 (x : Coord) (h : Valid x) : (517323 : ℤ) ≤ (-392 : ℤ) * x 0 + (-280 : ℤ) * x 1 + (-171 : ℤ) * x 2 + (-67 : ℤ) * x 3 + (31 : ℤ) * x 7 + (-39 : ℤ) * x 21 + (37 : ℤ) * x 24 + (59 : ℤ) * x 25 + (168 : ℤ) * x 26 + (273 : ℤ) * x 27 + (381 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0202 x h
  have r2 := rank5_0204 x h
  have r3 := rank5_0246 x h
  have r4 := rank_139 x h
  have r5 := rank_147 x h
  have r6 := rank_165 x h
  have r7 := rank5_0833 x h
  have r8 := rank5_0950 x h
  linear_combination 9 * r0 + 3 * r1 + 1 * r2 + 3 * r3 + 22 * r4 + 7 * r5 + 7 * r6 + 1 * r7 + 3 * r8

theorem cut5_1061 (x : Coord) (h : Valid x) : (324891 : ℤ) ≤ (-252 : ℤ) * x 0 + (-180 : ℤ) * x 1 + (-108 : ℤ) * x 2 + (-37 : ℤ) * x 3 + (15 : ℤ) * x 7 + (12 : ℤ) * x 20 + (9 : ℤ) * x 21 + (37 : ℤ) * x 25 + (104 : ℤ) * x 26 + (164 : ℤ) * x 27 + (236 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank5_0555 x h
  have r4 := rank5_0563 x h
  have r5 := rank_173 x h
  have r6 := rank_192 x h
  have r7 := rank5_1050 x h
  linear_combination 9 * r0 + 3 * r1 + 12 * r2 + 1 * r3 + 3 * r4 + 6 * r5 + 1 * r6 + 1 * r7

theorem cut5_1062 (x : Coord) (h : Valid x) : (324331 : ℤ) ≤ (-252 : ℤ) * x 0 + (-180 : ℤ) * x 1 + (-108 : ℤ) * x 2 + (-36 : ℤ) * x 3 + (15 : ℤ) * x 7 + (12 : ℤ) * x 20 + (9 : ℤ) * x 21 + (36 : ℤ) * x 25 + (104 : ℤ) * x 26 + (164 : ℤ) * x 27 + (236 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_113 x h
  have r2 := rank_127 x h
  have r3 := rank5_0559 x h
  have r4 := rank5_0563 x h
  have r5 := rank_173 x h
  have r6 := rank5_1050 x h
  linear_combination 9 * r0 + 3 * r1 + 12 * r2 + 1 * r3 + 3 * r4 + 7 * r5 + 1 * r6

theorem cut5_1063 (x : Coord) (h : Valid x) : (474574 : ℤ) ≤ (-360 : ℤ) * x 0 + (-260 : ℤ) * x 1 + (-156 : ℤ) * x 2 + (-52 : ℤ) * x 3 + (-30 : ℤ) * x 7 + (35 : ℤ) * x 9 + (38 : ℤ) * x 21 + (52 : ℤ) * x 25 + (152 : ℤ) * x 26 + (240 : ℤ) * x 27 + (341 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0289 x h
  have r4 := rank_120 x h
  have r5 := rank_165 x h
  have r6 := rank5_0831 x h
  have r7 := rank5_1055 x h
  linear_combination 9 * r0 + 4 * r1 + 14 * r2 + 1 * r3 + 4 * r4 + 16 * r5 + 3 * r6 + 1 * r7

theorem cut5_1064 (x : Coord) (h : Valid x) : (466067 : ℤ) ≤ (-345 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-147 : ℤ) * x 2 + (-51 : ℤ) * x 3 + (-38 : ℤ) * x 7 + (54 : ℤ) * x 21 + (-17 : ℤ) * x 23 + (52 : ℤ) * x 25 + (147 : ℤ) * x 26 + (241 : ℤ) * x 27 + (345 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0285 x h
  have r3 := rank5_0338 x h
  have r4 := rank_118 x h
  have r5 := rank5_0750 x h
  have r6 := rank5_0777 x h
  have r7 := rank_180 x h
  have r8 := rank5_0936 x h
  have r9 := rank5_1048 x h
  linear_combination 9 * r0 + 4 * r1 + 15 * r2 + 1 * r3 + 3 * r4 + 5 * r5 + 10 * r6 + 3 * r7 + 1 * r8 + 1 * r9

theorem cut5_1065 (x : Coord) (h : Valid x) : (685073 : ℤ) ≤ (-512 : ℤ) * x 0 + (-360 : ℤ) * x 1 + (-217 : ℤ) * x 2 + (-76 : ℤ) * x 3 + (-76 : ℤ) * x 7 + (54 : ℤ) * x 12 + (50 : ℤ) * x 21 + (76 : ℤ) * x 25 + (208 : ℤ) * x 26 + (352 : ℤ) * x 27 + (501 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0194 x h
  have r2 := rank_115 x h
  have r3 := rank5_0289 x h
  have r4 := rank5_0593 x h
  have r5 := rank5_0754 x h
  have r6 := rank5_0755 x h
  have r7 := rank5_0806 x h
  have r8 := rank5_0831 x h
  have r9 := rank5_1055 x h
  linear_combination 9 * r0 + 8 * r1 + 26 * r2 + 1 * r3 + 4 * r4 + 11 * r5 + 9 * r6 + 4 * r7 + 3 * r8 + 1 * r9

theorem cut5_1066 (x : Coord) (h : Valid x) : (4588722 : ℤ) ≤ (-3330 : ℤ) * x 0 + (-2490 : ℤ) * x 1 + (-1494 : ℤ) * x 2 + (-546 : ℤ) * x 3 + (-158 : ℤ) * x 4 + (2 : ℤ) * x 7 + (418 : ℤ) * x 21 + (596 : ℤ) * x 25 + (1338 : ℤ) * x 26 + (2334 : ℤ) * x 27 + (3330 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_106 x h
  have r3 := rank5_0194 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank5_0289 x h
  have r7 := rank5_0291 x h
  have r8 := rank_120 x h
  have r9 := rank_144 x h
  have r10 := rank_194 x h
  have r11 := rank5_0921 x h
  have r12 := rank5_1055 x h
  linear_combination 9 * r0 + 103 * r1 + 5 * r2 + 5 * r3 + 37 * r4 + 5 * r5 + 5 * r6 + 5 * r7 + 156 * r8 + 55 * r9 + 50 * r10 + 48 * r11 + 15 * r12

theorem cut5_1067 (x : Coord) (h : Valid x) : (2382643 : ℤ) ≤ (-1938 : ℤ) * x 0 + (-1286 : ℤ) * x 1 + (-714 : ℤ) * x 2 + (-95 : ℤ) * x 3 + (-48 : ℤ) * x 7 + (-89 : ℤ) * x 21 + (-264 : ℤ) * x 24 + (214 : ℤ) * x 25 + (770 : ℤ) * x 26 + (1399 : ℤ) * x 27 + (2051 : ℤ) * x 28 := by
  have r0 := rank5_0013 x h
  have r1 := rank5_0015 x h
  have r2 := rank5_0107 x h
  have r3 := rank_097 x h
  have r4 := rank_100 x h
  have r5 := rank_113 x h
  have r6 := rank_133 x h
  have r7 := rank_137 x h
  have r8 := rank_154 x h
  have r9 := rank5_0917 x h
  have r10 := rank5_1004 x h
  linear_combination 10 * r0 + 23 * r1 + 33 * r2 + 42 * r3 + 23 * r4 + 29 * r5 + 34 * r6 + 46 * r7 + 46 * r8 + 17 * r9 + 23 * r10

theorem cut5_1068 (x : Coord) (h : Valid x) : (861079 : ℤ) ≤ (-638 : ℤ) * x 0 + (-455 : ℤ) * x 1 + (-291 : ℤ) * x 2 + (-104 : ℤ) * x 3 + (-39 : ℤ) * x 7 + (47 : ℤ) * x 16 + (61 : ℤ) * x 21 + (97 : ℤ) * x 25 + (249 : ℤ) * x 26 + (441 : ℤ) * x 27 + (632 : ℤ) * x 28 := by
  have r0 := rank5_0025 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_102 x h
  have r4 := rank5_0246 x h
  have r5 := rank_113 x h
  have r6 := rank_120 x h
  have r7 := rank5_0563 x h
  have r8 := rank5_0593 x h
  have r9 := rank5_0740 x h
  have r10 := rank5_0884 x h
  linear_combination 10 * r0 + 4 * r1 + 4 * r2 + 3 * r3 + 3 * r4 + 22 * r5 + 11 * r6 + 1 * r7 + 2 * r8 + 30 * r9 + 7 * r10

theorem cut5_1069 (x : Coord) (h : Valid x) : (2615428 : ℤ) ≤ (-2042 : ℤ) * x 0 + (-1450 : ℤ) * x 1 + (-858 : ℤ) * x 2 + (-336 : ℤ) * x 3 + (141 : ℤ) * x 7 + (70 : ℤ) * x 15 + (150 : ℤ) * x 21 + (296 : ℤ) * x 25 + (761 : ℤ) * x 26 + (1338 : ℤ) * x 27 + (1930 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank5_0587 x h
  have r6 := rank5_0705 x h
  have r7 := rank_173 x h
  have r8 := rank_174 x h
  have r9 := rank_176 x h
  have r10 := rank_181 x h
  linear_combination 10 * r0 + 30 * r1 + 39 * r2 + 19 * r3 + 97 * r4 + 15 * r5 + 30 * r6 + 16 * r7 + 15 * r8 + 10 * r9 + 15 * r10

theorem cut5_1070 (x : Coord) (h : Valid x) : (9751867 : ℤ) ≤ (-7302 : ℤ) * x 0 + (-5346 : ℤ) * x 1 + (-3177 : ℤ) * x 2 + (-1134 : ℤ) * x 3 + (-417 : ℤ) * x 7 + (556 : ℤ) * x 14 + (839 : ℤ) * x 21 + (963 : ℤ) * x 25 + (2874 : ℤ) * x 26 + (5083 : ℤ) * x 27 + (7061 : ℤ) * x 28 := by
  have r0 := rank5_0031 x h
  have r1 := rank5_0043 x h
  have r2 := rank_097 x h
  have r3 := rank_101 x h
  have r4 := rank5_0242 x h
  have r5 := rank5_0343 x h
  have r6 := rank5_0376 x h
  have r7 := rank_120 x h
  have r8 := rank5_0597 x h
  have r9 := rank_150 x h
  have r10 := rank5_0831 x h
  have r11 := rank5_0878 x h
  have r12 := rank5_0985 x h
  have r13 := rank5_1035 x h
  linear_combination 10 * r0 + 38 * r1 + 4 * r2 + 206 * r3 + 181 * r4 + 10 * r5 + 35 * r6 + 258 * r7 + 5 * r8 + 134 * r9 + 45 * r10 + 161 * r11 + 10 * r12 + 10 * r13

theorem cut5_1071 (x : Coord) (h : Valid x) : (4385329 : ℤ) ≤ (-3329 : ℤ) * x 0 + (-2365 : ℤ) * x 1 + (-1416 : ℤ) * x 2 + (-452 : ℤ) * x 3 + (234 : ℤ) * x 7 + (-416 : ℤ) * x 15 + (24 : ℤ) * x 21 + (580 : ℤ) * x 25 + (1416 : ℤ) * x 26 + (2380 : ℤ) * x 27 + (3344 : ℤ) * x 28 := by
  have r0 := rank5_0032 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0260 x h
  have r4 := rank5_0261 x h
  have r5 := rank5_0277 x h
  have r6 := rank5_0499 x h
  have r7 := rank5_0502 x h
  have r8 := rank5_0633 x h
  have r9 := rank5_0646 x h
  have r10 := rank5_0730 x h
  have r11 := rank_187 x h
  have r12 := rank_191 x h
  linear_combination 10 * r0 + 16 * r1 + 92 * r2 + 9 * r3 + 19 * r4 + 12 * r5 + 128 * r6 + 38 * r7 + 6 * r8 + 24 * r9 + 30 * r10 + 30 * r11 + 68 * r12

theorem cut5_1072 (x : Coord) (h : Valid x) : (928431 : ℤ) ≤ (-686 : ℤ) * x 0 + (-476 : ℤ) * x 1 + (-266 : ℤ) * x 2 + (-104 : ℤ) * x 3 + (-75 : ℤ) * x 7 + (-40 : ℤ) * x 12 + (56 : ℤ) * x 21 + (115 : ℤ) * x 25 + (314 : ℤ) * x 26 + (476 : ℤ) * x 27 + (686 : ℤ) * x 28 := by
  have r0 := rank5_0040 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank5_0724 x h
  have r6 := rank5_0768 x h
  have r7 := rank_191 x h
  linear_combination 10 * r0 + 4 * r1 + 10 * r2 + 22 * r3 + 19 * r4 + 1 * r5 + 29 * r6 + 10 * r7

theorem cut5_1073 (x : Coord) (h : Valid x) : (930863 : ℤ) ≤ (-686 : ℤ) * x 0 + (-476 : ℤ) * x 1 + (-266 : ℤ) * x 2 + (-104 : ℤ) * x 3 + (-75 : ℤ) * x 7 + (-40 : ℤ) * x 12 + (37 : ℤ) * x 21 + (115 : ℤ) * x 25 + (314 : ℤ) * x 26 + (495 : ℤ) * x 27 + (686 : ℤ) * x 28 := by
  have r0 := rank5_0040 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank5_0458 x h
  have r5 := rank5_0724 x h
  have r6 := rank5_0768 x h
  have r7 := rank_191 x h
  linear_combination 10 * r0 + 4 * r1 + 10 * r2 + 22 * r3 + 19 * r4 + 1 * r5 + 29 * r6 + 10 * r7

theorem cut5_1074 (x : Coord) (h : Valid x) : (939665 : ℤ) ≤ (-705 : ℤ) * x 0 + (-495 : ℤ) * x 1 + (-307 : ℤ) * x 2 + (-104 : ℤ) * x 3 + (3 : ℤ) * x 7 + (-50 : ℤ) * x 12 + (77 : ℤ) * x 21 + (105 : ℤ) * x 25 + (314 : ℤ) * x 26 + (476 : ℤ) * x 27 + (686 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0285 x h
  have r4 := rank_127 x h
  have r5 := rank5_0708 x h
  have r6 := rank5_0768 x h
  have r7 := rank5_0774 x h
  have r8 := rank5_0866 x h
  linear_combination 10 * r0 + 4 * r1 + 10 * r2 + 22 * r3 + 19 * r4 + 1 * r5 + 7 * r6 + 22 * r7 + 10 * r8

theorem cut5_1075 (x : Coord) (h : Valid x) : (1424392 : ℤ) ≤ (-1118 : ℤ) * x 0 + (-790 : ℤ) * x 1 + (-462 : ℤ) * x 2 + (-149 : ℤ) * x 3 + (124 : ℤ) * x 7 + (-55 : ℤ) * x 8 + (32 : ℤ) * x 21 + (164 : ℤ) * x 25 + (462 : ℤ) * x 26 + (732 : ℤ) * x 27 + (1060 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank5_0541 x h
  have r6 := rank5_0718 x h
  have r7 := rank_173 x h
  linear_combination 10 * r0 + 10 * r1 + 26 * r2 + 1 * r3 + 58 * r4 + 15 * r5 + 15 * r6 + 29 * r7

theorem cut5_1076 (x : Coord) (h : Valid x) : (2133647 : ℤ) ≤ (-1595 : ℤ) * x 0 + (-1153 : ℤ) * x 1 + (-690 : ℤ) * x 2 + (-210 : ℤ) * x 3 + (-53 : ℤ) * x 7 + (-139 : ℤ) * x 18 + (251 : ℤ) * x 21 + (244 : ℤ) * x 25 + (635 : ℤ) * x 26 + (1115 : ℤ) * x 27 + (1595 : ℤ) * x 28 := by
  have r0 := rank5_0047 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0387 x h
  have r6 := rank_120 x h
  have r7 := rank5_0658 x h
  have r8 := rank_148 x h
  have r9 := rank_187 x h
  have r10 := rank5_0934 x h
  have r11 := rank5_1055 x h
  linear_combination 10 * r0 + 4 * r1 + 51 * r2 + 12 * r3 + 27 * r4 + 17 * r5 + 38 * r6 + 17 * r7 + 13 * r8 + 17 * r9 + 17 * r10 + 17 * r11

theorem cut5_1077 (x : Coord) (h : Valid x) : (3740610 : ℤ) ≤ (-2854 : ℤ) * x 0 + (-2026 : ℤ) * x 1 + (-1209 : ℤ) * x 2 + (-439 : ℤ) * x 3 + (-25 : ℤ) * x 7 + (182 : ℤ) * x 17 + (130 : ℤ) * x 21 + (406 : ℤ) * x 25 + (1209 : ℤ) * x 26 + (1899 : ℤ) * x 27 + (2727 : ℤ) * x 28 := by
  have r0 := rank5_0056 x h
  have r1 := rank_093 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_127 x h
  have r6 := rank5_0570 x h
  have r7 := rank_148 x h
  have r8 := rank5_0800 x h
  have r9 := rank5_0885 x h
  have r10 := rank5_0929 x h
  have r11 := rank5_1055 x h
  linear_combination 10 * r0 + 1 * r1 + 29 * r2 + 69 * r3 + 65 * r4 + 93 * r5 + 11 * r6 + 33 * r7 + 34 * r8 + 33 * r9 + 25 * r10 + 11 * r11

theorem cut5_1078 (x : Coord) (h : Valid x) : (2126970 : ℤ) ≤ (-1595 : ℤ) * x 0 + (-1115 : ℤ) * x 1 + (-635 : ℤ) * x 2 + (-244 : ℤ) * x 3 + (-268 : ℤ) * x 7 + (166 : ℤ) * x 10 + (81 : ℤ) * x 21 + (210 : ℤ) * x 25 + (690 : ℤ) * x 26 + (1115 : ℤ) * x 27 + (1595 : ℤ) * x 28 := by
  have r0 := rank_090 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank5_0438 x h
  have r6 := rank_123 x h
  have r7 := rank5_0645 x h
  have r8 := rank_148 x h
  have r9 := rank5_0873 x h
  have r10 := rank5_0890 x h
  have r11 := rank5_1048 x h
  have r12 := rank5_1055 x h
  linear_combination 10 * r0 + 4 * r1 + 51 * r2 + 12 * r3 + 27 * r4 + 44 * r5 + 11 * r6 + 17 * r7 + 13 * r8 + 17 * r9 + 17 * r10 + 10 * r11 + 7 * r12

theorem cut5_1079 (x : Coord) (h : Valid x) : (2558282 : ℤ) ≤ (-2016 : ℤ) * x 0 + (-1420 : ℤ) * x 1 + (-824 : ℤ) * x 2 + (-228 : ℤ) * x 3 + (153 : ℤ) * x 7 + (-163 : ℤ) * x 21 + (-70 : ℤ) * x 24 + (308 : ℤ) * x 25 + (824 : ℤ) * x 26 + (1420 : ℤ) * x 27 + (2016 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_138 x h
  have r6 := rank_154 x h
  have r7 := rank_173 x h
  have r8 := rank_185 x h
  linear_combination 10 * r0 + 10 * r1 + 67 * r2 + 17 * r3 + 71 * r4 + 35 * r5 + 35 * r6 + 18 * r7 + 35 * r8


end LeapsInBounds.Proofs.Golomb586Case5Direct
