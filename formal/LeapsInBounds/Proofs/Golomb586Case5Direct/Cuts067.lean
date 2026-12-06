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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank083
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank090
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank101
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank116
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank121
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank127
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1340 (x : Coord) (h : Valid x) : (4845781 : ℤ) ≤ (-3647 : ℤ) * x 0 + (-2519 : ℤ) * x 1 + (-1552 : ℤ) * x 2 + (-424 : ℤ) * x 3 + (-184 : ℤ) * x 7 + (-322 : ℤ) * x 20 + (74 : ℤ) * x 21 + (534 : ℤ) * x 25 + (1552 : ℤ) * x 26 + (2680 : ℤ) * x 27 + (3808 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0649 x h
  have r6 := rank5_0666 x h
  have r7 := rank_148 x h
  have r8 := rank_185 x h
  have r9 := rank_189 x h
  linear_combination 20 * r0 + 20 * r1 + 76 * r2 + 50 * r3 + 128 * r4 + 40 * r5 + 121 * r6 + 19 * r7 + 40 * r8 + 50 * r9

theorem cut5_1341 (x : Coord) (h : Valid x) : (4830571 : ℤ) ≤ (-3667 : ℤ) * x 0 + (-2539 : ℤ) * x 1 + (-1512 : ℤ) * x 2 + (-424 : ℤ) * x 3 + (-134 : ℤ) * x 7 + (-372 : ℤ) * x 20 + (74 : ℤ) * x 21 + (534 : ℤ) * x 25 + (1552 : ℤ) * x 26 + (2680 : ℤ) * x 27 + (3808 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0327 x h
  have r5 := rank5_0648 x h
  have r6 := rank5_0651 x h
  have r7 := rank5_0666 x h
  have r8 := rank_148 x h
  have r9 := rank_185 x h
  linear_combination 20 * r0 + 20 * r1 + 126 * r2 + 78 * r3 + 50 * r4 + 40 * r5 + 50 * r6 + 51 * r7 + 39 * r8 + 90 * r9

theorem cut5_1342 (x : Coord) (h : Valid x) : (4830431 : ℤ) ≤ (-3647 : ℤ) * x 0 + (-2519 : ℤ) * x 1 + (-1552 : ℤ) * x 2 + (-424 : ℤ) * x 3 + (-134 : ℤ) * x 7 + (-372 : ℤ) * x 20 + (74 : ℤ) * x 21 + (534 : ℤ) * x 25 + (1552 : ℤ) * x 26 + (2680 : ℤ) * x 27 + (3808 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0327 x h
  have r5 := rank5_0649 x h
  have r6 := rank5_0651 x h
  have r7 := rank5_0666 x h
  have r8 := rank_148 x h
  have r9 := rank_185 x h
  linear_combination 20 * r0 + 20 * r1 + 126 * r2 + 78 * r3 + 50 * r4 + 40 * r5 + 50 * r6 + 71 * r7 + 19 * r8 + 90 * r9

theorem cut5_1343 (x : Coord) (h : Valid x) : (4900537 : ℤ) ≤ (-3679 : ℤ) * x 0 + (-2543 : ℤ) * x 1 + (-1564 : ℤ) * x 2 + (-428 : ℤ) * x 3 + (-228 : ℤ) * x 7 + (-314 : ℤ) * x 20 + (118 : ℤ) * x 21 + (538 : ℤ) * x 25 + (1564 : ℤ) * x 26 + (2700 : ℤ) * x 27 + (3836 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0115 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_107 x h
  have r5 := rank_113 x h
  have r6 := rank5_0649 x h
  have r7 := rank5_0666 x h
  have r8 := rank_148 x h
  have r9 := rank_189 x h
  have r10 := rank_191 x h
  linear_combination 20 * r0 + 20 * r1 + 32 * r2 + 70 * r3 + 20 * r4 + 136 * r5 + 40 * r6 + 117 * r7 + 23 * r8 + 70 * r9 + 20 * r10

theorem cut5_1344 (x : Coord) (h : Valid x) : (1956724 : ℤ) ≤ (-1476 : ℤ) * x 0 + (-1020 : ℤ) * x 1 + (-624 : ℤ) * x 2 + (-168 : ℤ) * x 3 + (-13 : ℤ) * x 7 + (-92 : ℤ) * x 13 + (-121 : ℤ) * x 21 + (274 : ℤ) * x 25 + (624 : ℤ) * x 26 + (1080 : ℤ) * x 27 + (1536 : ℤ) * x 28 := by
  have r0 := rank5_0103 x h
  have r1 := rank5_0153 x h
  have r2 := rank_097 x h
  have r3 := rank5_0263 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank5_0528 x h
  have r7 := rank5_0637 x h
  have r8 := rank5_0709 x h
  have r9 := rank_185 x h
  have r10 := rank_191 x h
  have r11 := rank_198 x h
  have r12 := rank5_0951 x h
  linear_combination 20 * r0 + 40 * r1 + 7 * r2 + 6 * r3 + 9 * r4 + 57 * r5 + 20 * r6 + 3 * r7 + 26 * r8 + 3 * r9 + 3 * r10 + 20 * r11 + 14 * r12

theorem cut5_1345 (x : Coord) (h : Valid x) : (1384608 : ℤ) ≤ (-1016 : ℤ) * x 0 + (-710 : ℤ) * x 1 + (-404 : ℤ) * x 2 + (-137 : ℤ) * x 3 + (-88 : ℤ) * x 7 + (-87 : ℤ) * x 8 + (55 : ℤ) * x 21 + (169 : ℤ) * x 25 + (459 : ℤ) * x 26 + (730 : ℤ) * x 27 + (1029 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank5_0194 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank5_0581 x h
  have r6 := rank5_0611 x h
  have r7 := rank5_0648 x h
  have r8 := rank_177 x h
  have r9 := rank_191 x h
  have r10 := rank5_1055 x h
  linear_combination 20 * r0 + 7 * r1 + 9 * r2 + 30 * r3 + 26 * r4 + 9 * r5 + 7 * r6 + 13 * r7 + 7 * r8 + 16 * r9 + 9 * r10

theorem cut5_1346 (x : Coord) (h : Valid x) : (1387936 : ℤ) ≤ (-1016 : ℤ) * x 0 + (-710 : ℤ) * x 1 + (-404 : ℤ) * x 2 + (-137 : ℤ) * x 3 + (-88 : ℤ) * x 7 + (-87 : ℤ) * x 8 + (29 : ℤ) * x 21 + (169 : ℤ) * x 25 + (459 : ℤ) * x 26 + (756 : ℤ) * x 27 + (1029 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank5_0194 x h
  have r3 := rank_113 x h
  have r4 := rank5_0458 x h
  have r5 := rank5_0581 x h
  have r6 := rank5_0611 x h
  have r7 := rank5_0648 x h
  have r8 := rank_177 x h
  have r9 := rank_191 x h
  have r10 := rank5_1055 x h
  linear_combination 20 * r0 + 7 * r1 + 9 * r2 + 30 * r3 + 26 * r4 + 9 * r5 + 7 * r6 + 13 * r7 + 7 * r8 + 16 * r9 + 9 * r10

theorem cut5_1347 (x : Coord) (h : Valid x) : (12303931 : ℤ) ≤ (-9224 : ℤ) * x 0 + (-6400 : ℤ) * x 1 + (-3702 : ℤ) * x 2 + (-1145 : ℤ) * x 3 + (-116 : ℤ) * x 7 + (-1255 : ℤ) * x 14 + (-180 : ℤ) * x 21 + (1620 : ℤ) * x 25 + (3992 : ℤ) * x 26 + (6793 : ℤ) * x 27 + (9617 : ℤ) * x 28 := by
  have r0 := rank5_0022 x h
  have r1 := rank_092 x h
  have r2 := rank5_0107 x h
  have r3 := rank5_0150 x h
  have r4 := rank_100 x h
  have r5 := rank5_0262 x h
  have r6 := rank_112 x h
  have r7 := rank5_0480 x h
  have r8 := rank5_0497 x h
  have r9 := rank5_0553 x h
  have r10 := rank5_0655 x h
  have r11 := rank_161 x h
  have r12 := rank5_0944 x h
  have r13 := rank5_0945 x h
  have r14 := rank5_1017 x h
  linear_combination 21 * r0 + 30 * r1 + 21 * r2 + 166 * r3 + 106 * r4 + 126 * r5 + 68 * r6 + 223 * r7 + 153 * r8 + 21 * r9 + 44 * r10 + 223 * r11 + 39 * r12 + 148 * r13 + 23 * r14

theorem cut5_1348 (x : Coord) (h : Valid x) : (2849048 : ℤ) ≤ (-2219 : ℤ) * x 0 + (-1567 : ℤ) * x 1 + (-937 : ℤ) * x 2 + (-347 : ℤ) * x 3 + (59 : ℤ) * x 7 + (155 : ℤ) * x 15 + (176 : ℤ) * x 21 + (307 : ℤ) * x 25 + (813 : ℤ) * x 26 + (1465 : ℤ) * x 27 + (2095 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0145 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank5_0618 x h
  have r6 := rank5_0705 x h
  have r7 := rank_176 x h
  have r8 := rank5_0881 x h
  have r9 := rank5_0898 x h
  have r10 := rank5_0961 x h
  linear_combination 21 * r0 + 56 * r1 + 15 * r2 + 26 * r3 + 102 * r4 + 22 * r5 + 22 * r6 + 6 * r7 + 15 * r8 + 19 * r9 + 22 * r10

theorem cut5_1349 (x : Coord) (h : Valid x) : (2701524 : ℤ) ≤ (-2034 : ℤ) * x 0 + (-1406 : ℤ) * x 1 + (-778 : ℤ) * x 2 + (-283 : ℤ) * x 3 + (-199 : ℤ) * x 7 + (-121 : ℤ) * x 13 + (286 : ℤ) * x 21 + (317 : ℤ) * x 25 + (778 : ℤ) * x 26 + (1406 : ℤ) * x 27 + (2034 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_118 x h
  have r6 := rank_148 x h
  have r7 := rank5_0936 x h
  have r8 := rank5_0979 x h
  linear_combination 21 * r0 + 34 * r1 + 21 * r2 + 13 * r3 + 27 * r4 + 101 * r5 + 31 * r6 + 34 * r7 + 32 * r8

theorem cut5_1350 (x : Coord) (h : Valid x) : (2741855 : ℤ) ≤ (-2135 : ℤ) * x 0 + (-1507 : ℤ) * x 1 + (-879 : ℤ) * x 2 + (-296 : ℤ) * x 3 + (117 : ℤ) * x 7 + (-121 : ℤ) * x 13 + (286 : ℤ) * x 21 + (317 : ℤ) * x 25 + (778 : ℤ) * x 26 + (1406 : ℤ) * x 27 + (2034 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_146 x h
  have r6 := rank_148 x h
  have r7 := rank5_0936 x h
  have r8 := rank5_0939 x h
  have r9 := rank5_0979 x h
  linear_combination 21 * r0 + 34 * r1 + 34 * r2 + 27 * r3 + 101 * r4 + 13 * r5 + 18 * r6 + 21 * r7 + 13 * r8 + 32 * r9

theorem cut5_1351 (x : Coord) (h : Valid x) : (3627598 : ℤ) ≤ (-2741 : ℤ) * x 0 + (-1919 : ℤ) * x 1 + (-1124 : ℤ) * x 2 + (-374 : ℤ) * x 3 + (77 : ℤ) * x 7 + (-262 : ℤ) * x 12 + (-29 : ℤ) * x 21 + (446 : ℤ) * x 25 + (1196 : ℤ) * x 26 + (1954 : ℤ) * x 27 + (2776 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank5_0094 x h
  have r2 := rank5_0155 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank5_0636 x h
  have r7 := rank5_0708 x h
  have r8 := rank5_0768 x h
  have r9 := rank5_0861 x h
  have r10 := rank5_0912 x h
  have r11 := rank5_0932 x h
  have r12 := rank5_0970 x h
  linear_combination 21 * r0 + 19 * r1 + 54 * r2 + 8 * r3 + 68 * r4 + 89 * r5 + 8 * r6 + 21 * r7 + 64 * r8 + 27 * r9 + 8 * r10 + 8 * r11 + 16 * r12

theorem cut5_1352 (x : Coord) (h : Valid x) : (7082658 : ℤ) ≤ (-5236 : ℤ) * x 0 + (-3804 : ℤ) * x 1 + (-2240 : ℤ) * x 2 + (-719 : ℤ) * x 3 + (-412 : ℤ) * x 7 + (-255 : ℤ) * x 19 + (825 : ℤ) * x 21 + (782 : ℤ) * x 25 + (2151 : ℤ) * x 26 + (3672 : ℤ) * x 27 + (5236 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank_120 x h
  have r7 := rank5_0722 x h
  have r8 := rank5_0786 x h
  have r9 := rank_180 x h
  have r10 := rank5_1051 x h
  linear_combination 21 * r0 + 13 * r1 + 43 * r2 + 129 * r3 + 60 * r4 + 106 * r5 + 132 * r6 + 63 * r7 + 43 * r8 + 129 * r9 + 43 * r10

theorem cut5_1353 (x : Coord) (h : Valid x) : (3082597 : ℤ) ≤ (-2401 : ℤ) * x 0 + (-1697 : ℤ) * x 1 + (-993 : ℤ) * x 2 + (-298 : ℤ) * x 3 + (190 : ℤ) * x 7 + (-229 : ℤ) * x 14 + (171 : ℤ) * x 21 + (402 : ℤ) * x 25 + (993 : ℤ) * x 26 + (1579 : ℤ) * x 27 + (2283 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank5_0149 x h
  have r2 := rank5_0150 x h
  have r3 := rank5_0169 x h
  have r4 := rank5_0173 x h
  have r5 := rank_112 x h
  have r6 := rank5_0441 x h
  have r7 := rank_127 x h
  have r8 := rank5_0448 x h
  have r9 := rank_161 x h
  have r10 := rank_191 x h
  have r11 := rank5_0945 x h
  have r12 := rank5_0991 x h
  linear_combination 21 * r0 + 21 * r1 + 1 * r2 + 28 * r3 + 22 * r4 + 28 * r5 + 54 * r6 + 43 * r7 + 21 * r8 + 54 * r9 + 37 * r10 + 13 * r11 + 9 * r12

theorem cut5_1354 (x : Coord) (h : Valid x) : (5584901 : ℤ) ≤ (-4255 : ℤ) * x 0 + (-2995 : ℤ) * x 1 + (-1735 : ℤ) * x 2 + (-613 : ℤ) * x 3 + (228 : ℤ) * x 7 + (-479 : ℤ) * x 8 + (637 : ℤ) * x 21 + (629 : ℤ) * x 25 + (1601 : ℤ) * x 26 + (2861 : ℤ) * x 27 + (4121 : ℤ) * x 28 := by
  have r0 := rank5_0052 x h
  have r1 := rank5_0099 x h
  have r2 := rank5_0156 x h
  have r3 := rank_100 x h
  have r4 := rank5_0193 x h
  have r5 := rank5_0292 x h
  have r6 := rank5_0330 x h
  have r7 := rank5_0335 x h
  have r8 := rank_121 x h
  have r9 := rank5_0648 x h
  have r10 := rank5_0650 x h
  have r11 := rank_180 x h
  have r12 := rank5_0939 x h
  have r13 := rank5_0984 x h
  have r14 := rank5_1055 x h
  linear_combination 21 * r0 + 16 * r1 + 73 * r2 + 37 * r3 + 16 * r4 + 45 * r5 + 13 * r6 + 20 * r7 + 194 * r8 + 43 * r9 + 17 * r10 + 41 * r11 + 16 * r12 + 62 * r13 + 16 * r14

theorem cut5_1355 (x : Coord) (h : Valid x) : (2135183 : ℤ) ≤ (-1590 : ℤ) * x 0 + (-1106 : ℤ) * x 1 + (-711 : ℤ) * x 2 + (-227 : ℤ) * x 3 + (-123 : ℤ) * x 7 + (192 : ℤ) * x 16 + (-158 : ℤ) * x 21 + (227 : ℤ) * x 25 + (711 : ℤ) * x 26 + (1154 : ℤ) * x 27 + (1631 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0468 x h
  have r5 := rank5_0673 x h
  have r6 := rank5_0766 x h
  have r7 := rank5_0775 x h
  have r8 := rank5_0813 x h
  have r9 := rank5_0843 x h
  linear_combination 21 * r0 + 17 * r1 + 21 * r2 + 29 * r3 + 70 * r4 + 15 * r5 + 19 * r6 + 22 * r7 + 7 * r8 + 21 * r9

theorem cut5_1356 (x : Coord) (h : Valid x) : (3671537 : ℤ) ≤ (-2822 : ℤ) * x 0 + (-1990 : ℤ) * x 1 + (-1158 : ℤ) * x 2 + (-446 : ℤ) * x 3 + (44 : ℤ) * x 7 + (208 : ℤ) * x 15 + (-204 : ℤ) * x 21 + (416 : ℤ) * x 25 + (1158 : ℤ) * x 26 + (1981 : ℤ) * x 27 + (2813 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0062 x h
  have r2 := rank5_0132 x h
  have r3 := rank5_0145 x h
  have r4 := rank_098 x h
  have r5 := rank_113 x h
  have r6 := rank_136 x h
  have r7 := rank5_0573 x h
  have r8 := rank_144 x h
  have r9 := rank5_0705 x h
  have r10 := rank5_0881 x h
  have r11 := rank5_0957 x h
  have r12 := rank5_0960 x h
  linear_combination 21 * r0 + 9 * r1 + 30 * r2 + 19 * r3 + 40 * r4 + 33 * r5 + 125 * r6 + 9 * r7 + 10 * r8 + 48 * r9 + 30 * r10 + 10 * r11 + 32 * r12

theorem cut5_1357 (x : Coord) (h : Valid x) : (7602398 : ℤ) ≤ (-5613 : ℤ) * x 0 + (-3887 : ℤ) * x 1 + (-2161 : ℤ) * x 2 + (-857 : ℤ) * x 3 + (-835 : ℤ) * x 7 + (304 : ℤ) * x 15 + (-375 : ℤ) * x 21 + (920 : ℤ) * x 25 + (2442 : ℤ) * x 26 + (4168 : ℤ) * x 27 + (5894 : ℤ) * x 28 := by
  have r0 := rank5_0062 x h
  have r1 := rank5_0102 x h
  have r2 := rank5_0145 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_144 x h
  have r7 := rank_148 x h
  have r8 := rank5_0925 x h
  have r9 := rank5_0957 x h
  have r10 := rank5_0960 x h
  linear_combination 21 * r0 + 21 * r1 + 79 * r2 + 121 * r3 + 72 * r4 + 281 * r5 + 79 * r6 + 6 * r7 + 42 * r8 + 79 * r9 + 62 * r10

theorem cut5_1358 (x : Coord) (h : Valid x) : (1150716 : ℤ) ≤ (-899 : ℤ) * x 0 + (-633 : ℤ) * x 1 + (-367 : ℤ) * x 2 + (-120 : ℤ) * x 3 + (-52 : ℤ) * x 5 + (78 : ℤ) * x 7 + (88 : ℤ) * x 21 + (141 : ℤ) * x 25 + (322 : ℤ) * x 26 + (588 : ℤ) * x 27 + (854 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank5_0840 x h
  have r6 := rank5_0952 x h
  linear_combination 21 * r0 + 15 * r1 + 10 * r2 + 45 * r3 + 13 * r4 + 10 * r5 + 19 * r6

theorem cut5_1359 (x : Coord) (h : Valid x) : (3151554 : ℤ) ≤ (-2499 : ℤ) * x 0 + (-1755 : ℤ) * x 1 + (-1011 : ℤ) * x 2 + (-298 : ℤ) * x 3 + (167 : ℤ) * x 7 + (117 : ℤ) * x 21 + (-226 : ℤ) * x 23 + (371 : ℤ) * x 25 + (1032 : ℤ) * x 26 + (1679 : ℤ) * x 27 + (2423 : ℤ) * x 28 := by
  have r0 := rank5_0123 x h
  have r1 := rank5_0138 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank5_0541 x h
  have r5 := rank5_0542 x h
  have r6 := rank_148 x h
  have r7 := rank_157 x h
  have r8 := rank5_0718 x h
  have r9 := rank5_0837 x h
  have r10 := rank5_0840 x h
  have r11 := rank5_0843 x h
  linear_combination 21 * r0 + 93 * r1 + 28 * r2 + 76 * r3 + 10 * r4 + 21 * r5 + 22 * r6 + 21 * r7 + 31 * r8 + 21 * r9 + 7 * r10 + 21 * r11


end LeapsInBounds.Proofs.Golomb586Case5Direct
