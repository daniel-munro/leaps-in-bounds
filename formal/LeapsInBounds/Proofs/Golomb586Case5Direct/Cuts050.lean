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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank039
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank113
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank121
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank130
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_1000 (x : Coord) (h : Valid x) : (3738399 : ℤ) ≤ (-2764 : ℤ) * x 0 + (-1908 : ℤ) * x 1 + (-1187 : ℤ) * x 2 + (-412 : ℤ) * x 3 + (-202 : ℤ) * x 7 + (-258 : ℤ) * x 21 + (302 : ℤ) * x 23 + (390 : ℤ) * x 25 + (1187 : ℤ) * x 26 + (1998 : ℤ) * x 27 + (2854 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0074 x h
  have r2 := rank5_0125 x h
  have r3 := rank_115 x h
  have r4 := rank5_0318 x h
  have r5 := rank_133 x h
  have r6 := rank5_0593 x h
  have r7 := rank_148 x h
  have r8 := rank5_0862 x h
  have r9 := rank5_0951 x h
  linear_combination 7 * r0 + 74 * r1 + 30 * r2 + 20 * r3 + 15 * r4 + 135 * r5 + 15 * r6 + 38 * r7 + 35 * r8 + 59 * r9

theorem cut5_1001 (x : Coord) (h : Valid x) : (2410872 : ℤ) ≤ (-1806 : ℤ) * x 0 + (-1258 : ℤ) * x 1 + (-710 : ℤ) * x 2 + (-238 : ℤ) * x 3 + (-197 : ℤ) * x 7 + (119 : ℤ) * x 21 + (-106 : ℤ) * x 22 + (346 : ℤ) * x 25 + (786 : ℤ) * x 26 + (1258 : ℤ) * x 27 + (1806 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_094 x h
  have r2 := rank_111 x h
  have r3 := rank_113 x h
  have r4 := rank_123 x h
  have r5 := rank_148 x h
  have r6 := rank_191 x h
  have r7 := rank5_0951 x h
  linear_combination 7 * r0 + 2 * r1 + 53 * r2 + 47 * r3 + 76 * r4 + 34 * r5 + 53 * r6 + 2 * r7

theorem cut5_1002 (x : Coord) (h : Valid x) : (2080467 : ℤ) ≤ (-1538 : ℤ) * x 0 + (-1068 : ℤ) * x 1 + (-677 : ℤ) * x 2 + (-207 : ℤ) * x 3 + (-52 : ℤ) * x 7 + (-126 : ℤ) * x 17 + (-49 : ℤ) * x 21 + (276 : ℤ) * x 25 + (677 : ℤ) * x 26 + (1147 : ℤ) * x 27 + (1617 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_100 x h
  have r2 := rank5_0213 x h
  have r3 := rank5_0299 x h
  have r4 := rank_133 x h
  have r5 := rank5_0639 x h
  have r6 := rank_185 x h
  have r7 := rank_196 x h
  have r8 := rank5_0947 x h
  linear_combination 7 * r0 + 39 * r1 + 18 * r2 + 18 * r3 + 79 * r4 + 23 * r5 + 23 * r6 + 23 * r7 + 5 * r8

theorem cut5_1003 (x : Coord) (h : Valid x) : (2097752 : ℤ) ≤ (-1617 : ℤ) * x 0 + (-1147 : ℤ) * x 1 + (-677 : ℤ) * x 2 + (-207 : ℤ) * x 3 + (106 : ℤ) * x 7 + (-108 : ℤ) * x 17 + (-49 : ℤ) * x 21 + (258 : ℤ) * x 25 + (677 : ℤ) * x 26 + (1147 : ℤ) * x 27 + (1617 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank5_0639 x h
  have r5 := rank_185 x h
  have r6 := rank_196 x h
  have r7 := rank5_0947 x h
  linear_combination 7 * r0 + 57 * r1 + 18 * r2 + 79 * r3 + 23 * r4 + 23 * r5 + 23 * r6 + 5 * r7

theorem cut5_1004 (x : Coord) (h : Valid x) : (3059469 : ℤ) ≤ (-2352 : ℤ) * x 0 + (-1666 : ℤ) * x 1 + (-980 : ℤ) * x 2 + (-401 : ℤ) * x 3 + (96 : ℤ) * x 7 + (130 : ℤ) * x 10 + (-175 : ℤ) * x 21 + (350 : ℤ) * x 25 + (980 : ℤ) * x 26 + (1666 : ℤ) * x 27 + (2352 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_105 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_158 x h
  have r7 := rank_178 x h
  linear_combination 7 * r0 + 7 * r1 + 8 * r2 + 58 * r3 + 40 * r4 + 116 * r5 + 49 * r6 + 58 * r7

theorem cut5_1005 (x : Coord) (h : Valid x) : (1623920 : ℤ) ≤ (-1275 : ℤ) * x 0 + (-903 : ℤ) * x 1 + (-531 : ℤ) * x 2 + (-192 : ℤ) * x 3 + (6 : ℤ) * x 7 + (168 : ℤ) * x 10 + (-82 : ℤ) * x 21 + (192 : ℤ) * x 25 + (509 : ℤ) * x 26 + (881 : ℤ) * x 27 + (1227 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank5_0158 x h
  have r3 := rank_105 x h
  have r4 := rank5_0245 x h
  have r5 := rank5_0479 x h
  have r6 := rank_136 x h
  have r7 := rank_148 x h
  have r8 := rank5_0703 x h
  have r9 := rank_178 x h
  have r10 := rank5_0962 x h
  linear_combination 7 * r0 + 7 * r1 + 26 * r2 + 7 * r3 + 26 * r4 + 22 * r5 + 35 * r6 + 1 * r7 + 26 * r8 + 7 * r9 + 22 * r10

theorem cut5_1006 (x : Coord) (h : Valid x) : (1032128 : ℤ) ≤ (-812 : ℤ) * x 0 + (-572 : ℤ) * x 1 + (-332 : ℤ) * x 2 + (-109 : ℤ) * x 3 + (-6 : ℤ) * x 7 + (88 : ℤ) * x 11 + (-23 : ℤ) * x 21 + (92 : ℤ) * x 25 + (332 : ℤ) * x 26 + (567 : ℤ) * x 27 + (775 : ℤ) * x 28 := by
  have r0 := rank5_0077 x h
  have r1 := rank_098 x h
  have r2 := rank5_0247 x h
  have r3 := rank_136 x h
  have r4 := rank_139 x h
  have r5 := rank5_0621 x h
  have r6 := rank5_0661 x h
  have r7 := rank_148 x h
  have r8 := rank_165 x h
  have r9 := rank5_0869 x h
  linear_combination 7 * r0 + 22 * r1 + 25 * r2 + 16 * r3 + 10 * r4 + 7 * r5 + 10 * r6 + 1 * r7 + 5 * r8 + 17 * r9

theorem cut5_1007 (x : Coord) (h : Valid x) : (1181107 : ℤ) ≤ (-863 : ℤ) * x 0 + (-597 : ℤ) * x 1 + (-378 : ℤ) * x 2 + (-147 : ℤ) * x 3 + (-72 : ℤ) * x 7 + (83 : ℤ) * x 20 + (-83 : ℤ) * x 21 + (150 : ℤ) * x 25 + (371 : ℤ) * x 26 + (637 : ℤ) * x 27 + (899 : ℤ) * x 28 := by
  have r0 := rank5_0081 x h
  have r1 := rank5_0138 x h
  have r2 := rank_098 x h
  have r3 := rank5_0280 x h
  have r4 := rank5_0360 x h
  have r5 := rank_133 x h
  have r6 := rank5_0514 x h
  have r7 := rank5_0563 x h
  have r8 := rank5_0626 x h
  have r9 := rank_192 x h
  have r10 := rank5_0949 x h
  have r11 := rank5_0972 x h
  have r12 := rank5_0973 x h
  linear_combination 7 * r0 + 14 * r1 + 14 * r2 + 2 * r3 + 7 * r4 + 47 * r5 + 4 * r6 + 7 * r7 + 4 * r8 + 14 * r9 + 4 * r10 + 3 * r11 + 6 * r12

theorem cut5_1008 (x : Coord) (h : Valid x) : (2235832 : ℤ) ≤ (-1736 : ℤ) * x 0 + (-1232 : ℤ) * x 1 + (-728 : ℤ) * x 2 + (-224 : ℤ) * x 3 + (98 : ℤ) * x 7 + (-137 : ℤ) * x 16 + (202 : ℤ) * x 21 + (270 : ℤ) * x 25 + (675 : ℤ) * x 26 + (1154 : ℤ) * x 27 + (1658 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0173 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0397 x h
  have r6 := rank5_0452 x h
  have r7 := rank5_0662 x h
  have r8 := rank_180 x h
  have r9 := rank_191 x h
  linear_combination 7 * r0 + 2 * r1 + 28 * r2 + 25 * r3 + 31 * r4 + 53 * r5 + 25 * r6 + 28 * r7 + 7 * r8 + 46 * r9

theorem cut5_1009 (x : Coord) (h : Valid x) : (1811702 : ℤ) ≤ (-1358 : ℤ) * x 0 + (-946 : ℤ) * x 1 + (-590 : ℤ) * x 2 + (-180 : ℤ) * x 3 + (-91 : ℤ) * x 7 + (158 : ℤ) * x 21 + (-82 : ℤ) * x 22 + (251 : ℤ) * x 25 + (534 : ℤ) * x 26 + (946 : ℤ) * x 27 + (1358 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_111 x h
  have r2 := rank_113 x h
  have r3 := rank_119 x h
  have r4 := rank_148 x h
  have r5 := rank5_0677 x h
  have r6 := rank5_0679 x h
  have r7 := rank_180 x h
  have r8 := rank_191 x h
  have r9 := rank5_0980 x h
  linear_combination 7 * r0 + 39 * r1 + 37 * r2 + 56 * r3 + 22 * r4 + 2 * r5 + 2 * r6 + 7 * r7 + 32 * r8 + 2 * r9

theorem cut5_1010 (x : Coord) (h : Valid x) : (1605061 : ℤ) ≤ (-1253 : ℤ) * x 0 + (-887 : ℤ) * x 1 + (-521 : ℤ) * x 2 + (-155 : ℤ) * x 3 + (79 : ℤ) * x 7 + (-90 : ℤ) * x 17 + (92 : ℤ) * x 21 + (194 : ℤ) * x 25 + (521 : ℤ) * x 26 + (827 : ℤ) * x 27 + (1193 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank5_0639 x h
  have r5 := rank_185 x h
  have r6 := rank_196 x h
  have r7 := rank5_0947 x h
  linear_combination 7 * r0 + 44 * r1 + 15 * r2 + 60 * r3 + 18 * r4 + 11 * r5 + 18 * r6 + 10 * r7

theorem cut5_1011 (x : Coord) (h : Valid x) : (847869 : ℤ) ≤ (-661 : ℤ) * x 0 + (-469 : ℤ) * x 1 + (-277 : ℤ) * x 2 + (-96 : ℤ) * x 3 + (-17 : ℤ) * x 5 + (66 : ℤ) * x 7 + (20 : ℤ) * x 21 + (103 : ℤ) * x 25 + (277 : ℤ) * x 26 + (431 : ℤ) * x 27 + (623 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank_158 x h
  have r5 := rank5_0840 x h
  have r6 := rank_173 x h
  linear_combination 7 * r0 + 18 * r1 + 3 * r2 + 38 * r3 + 11 * r4 + 3 * r5 + 16 * r6

theorem cut5_1012 (x : Coord) (h : Valid x) : (1126366 : ℤ) ≤ (-889 : ℤ) * x 0 + (-627 : ℤ) * x 1 + (-365 : ℤ) * x 2 + (-118 : ℤ) * x 3 + (52 : ℤ) * x 7 + (90 : ℤ) * x 21 + (-26 : ℤ) * x 23 + (125 : ℤ) * x 25 + (324 : ℤ) * x 26 + (586 : ℤ) * x 27 + (848 : ℤ) * x 28 := by
  have r0 := rank5_0095 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank5_0840 x h
  have r6 := rank5_0952 x h
  linear_combination 7 * r0 + 31 * r1 + 12 * r2 + 41 * r3 + 13 * r4 + 12 * r5 + 15 * r6

theorem cut5_1013 (x : Coord) (h : Valid x) : (772618 : ℤ) ≤ (-593 : ℤ) * x 0 + (-419 : ℤ) * x 1 + (-245 : ℤ) * x 2 + (-74 : ℤ) * x 3 + (72 : ℤ) * x 7 + (-59 : ℤ) * x 8 + (-64 : ℤ) * x 21 + (115 : ℤ) * x 25 + (249 : ℤ) * x 26 + (422 : ℤ) * x 27 + (596 : ℤ) * x 28 := by
  have r0 := rank5_0097 x h
  have r1 := rank5_0156 x h
  have r2 := rank_136 x h
  have r3 := rank5_0527 x h
  have r4 := rank5_0540 x h
  have r5 := rank5_0566 x h
  have r6 := rank5_0632 x h
  have r7 := rank_173 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  have r10 := rank5_0966 x h
  have r11 := rank5_1046 x h
  linear_combination 7 * r0 + 16 * r1 + 23 * r2 + 10 * r3 + 9 * r4 + 1 * r5 + 3 * r6 + 3 * r7 + 8 * r8 + 3 * r9 + 3 * r10 + 1 * r11

theorem cut5_1014 (x : Coord) (h : Valid x) : (1080374 : ℤ) ≤ (-793 : ℤ) * x 0 + (-549 : ℤ) * x 1 + (-345 : ℤ) * x 2 + (-120 : ℤ) * x 3 + (-82 : ℤ) * x 7 + (43 : ℤ) * x 15 + (-55 : ℤ) * x 21 + (134 : ℤ) * x 25 + (345 : ℤ) * x 26 + (589 : ℤ) * x 27 + (833 : ℤ) * x 28 := by
  have r0 := rank5_0101 x h
  have r1 := rank5_0145 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_133 x h
  have r5 := rank_144 x h
  have r6 := rank_148 x h
  have r7 := rank5_0925 x h
  have r8 := rank5_0957 x h
  have r9 := rank5_0960 x h
  linear_combination 7 * r0 + 10 * r1 + 17 * r2 + 10 * r3 + 40 * r4 + 10 * r5 + 2 * r6 + 7 * r7 + 10 * r8 + 9 * r9

theorem cut5_1015 (x : Coord) (h : Valid x) : (558635 : ℤ) ≤ (-433 : ℤ) * x 0 + (-301 : ℤ) * x 1 + (-170 : ℤ) * x 2 + (-49 : ℤ) * x 3 + (6 : ℤ) * x 7 + (-47 : ℤ) * x 20 + (-13 : ℤ) * x 21 + (80 : ℤ) * x 25 + (177 : ℤ) * x 26 + (309 : ℤ) * x 27 + (441 : ℤ) * x 28 := by
  have r0 := rank5_0109 x h
  have r1 := rank5_0156 x h
  have r2 := rank_097 x h
  have r3 := rank_113 x h
  have r4 := rank5_0327 x h
  have r5 := rank5_0528 x h
  have r6 := rank5_0648 x h
  have r7 := rank5_0651 x h
  have r8 := rank_157 x h
  have r9 := rank_158 x h
  have r10 := rank_185 x h
  linear_combination 7 * r0 + 7 * r1 + 6 * r2 + 1 * r3 + 9 * r4 + 8 * r5 + 7 * r6 + 1 * r7 + 8 * r8 + 4 * r9 + 8 * r10

theorem cut5_1016 (x : Coord) (h : Valid x) : (417219 : ℤ) ≤ (-321 : ℤ) * x 0 + (-221 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-32 : ℤ) * x 3 + (-14 : ℤ) * x 7 + (14 : ℤ) * x 21 + (-47 : ℤ) * x 23 + (53 : ℤ) * x 25 + (136 : ℤ) * x 26 + (232 : ℤ) * x 27 + (332 : ℤ) * x 28 := by
  have r0 := rank5_0137 x h
  have r1 := rank5_0138 x h
  have r2 := rank5_0252 x h
  have r3 := rank_113 x h
  have r4 := rank5_0568 x h
  have r5 := rank5_0571 x h
  have r6 := rank5_0701 x h
  have r7 := rank_157 x h
  have r8 := rank5_0906 x h
  have r9 := rank5_0951 x h
  have r10 := rank5_1047 x h
  linear_combination 7 * r0 + 9 * r1 + 9 * r2 + 3 * r3 + 1 * r4 + 3 * r5 + 4 * r6 + 7 * r7 + 3 * r8 + 3 * r9 + 1 * r10

theorem cut5_1017 (x : Coord) (h : Valid x) : (408632 : ℤ) ≤ (-308 : ℤ) * x 0 + (-220 : ℤ) * x 1 + (-132 : ℤ) * x 2 + (-48 : ℤ) * x 3 + (-18 : ℤ) * x 4 + (33 : ℤ) * x 7 + (-25 : ℤ) * x 21 + (58 : ℤ) * x 25 + (132 : ℤ) * x 26 + (220 : ℤ) * x 27 + (308 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0172 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_138 x h
  have r5 := rank_154 x h
  have r6 := rank_185 x h
  have r7 := rank5_0921 x h
  linear_combination 7 * r0 + 4 * r1 + 1 * r2 + 13 * r3 + 5 * r4 + 5 * r5 + 5 * r6 + 4 * r7

theorem cut5_1018 (x : Coord) (h : Valid x) : (395028 : ℤ) ≤ (-292 : ℤ) * x 0 + (-204 : ℤ) * x 1 + (-127 : ℤ) * x 2 + (-44 : ℤ) * x 3 + (-29 : ℤ) * x 7 + (45 : ℤ) * x 21 + (-13 : ℤ) * x 23 + (44 : ℤ) * x 25 + (124 : ℤ) * x 26 + (204 : ℤ) * x 27 + (292 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank5_0285 x h
  have r3 := rank_119 x h
  have r4 := rank5_0737 x h
  have r5 := rank5_0750 x h
  have r6 := rank5_0777 x h
  have r7 := rank_180 x h
  have r8 := rank5_1055 x h
  linear_combination 7 * r0 + 4 * r1 + 13 * r2 + 3 * r3 + 1 * r4 + 4 * r5 + 8 * r6 + 3 * r7 + 1 * r8

theorem cut5_1019 (x : Coord) (h : Valid x) : (1193668 : ℤ) ≤ (-903 : ℤ) * x 0 + (-645 : ℤ) * x 1 + (-387 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (10 : ℤ) * x 7 + (85 : ℤ) * x 21 + (44 : ℤ) * x 24 + (138 : ℤ) * x 25 + (349 : ℤ) * x 26 + (607 : ℤ) * x 27 + (855 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank5_0246 x h
  have r4 := rank_113 x h
  have r5 := rank5_0329 x h
  have r6 := rank_121 x h
  have r7 := rank5_0622 x h
  have r8 := rank_146 x h
  have r9 := rank5_0893 x h
  have r10 := rank5_0949 x h
  have r11 := rank5_1055 x h
  linear_combination 7 * r0 + 19 * r1 + 5 * r2 + 5 * r3 + 6 * r4 + 5 * r5 + 38 * r6 + 5 * r7 + 10 * r8 + 15 * r9 + 9 * r10 + 5 * r11


end LeapsInBounds.Proofs.Golomb586Case5Direct
