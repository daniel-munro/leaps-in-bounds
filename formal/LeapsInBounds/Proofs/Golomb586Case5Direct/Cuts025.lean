/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank101
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank104
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank117
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank122
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank128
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

theorem cut5_0500 (x : Coord) (h : Valid x) : (403705 : ℤ) ≤ (-299 : ℤ) * x 0 + (-209 : ℤ) * x 1 + (-134 : ℤ) * x 2 + (-47 : ℤ) * x 3 + (-28 : ℤ) * x 7 + (21 : ℤ) * x 21 + (54 : ℤ) * x 22 + (45 : ℤ) * x 25 + (120 : ℤ) * x 26 + (194 : ℤ) * x 27 + (283 : ℤ) * x 28 := by
  have r0 := rank5_0182 x h
  have r1 := rank_104 x h
  have r2 := rank5_0184 x h
  have r3 := rank5_0232 x h
  have r4 := rank5_0233 x h
  have r5 := rank5_0561 x h
  have r6 := rank5_0592 x h
  have r7 := rank5_0618 x h
  have r8 := rank5_0796 x h
  have r9 := rank5_0803 x h
  have r10 := rank_181 x h
  have r11 := rank5_1029 x h
  linear_combination 4 * r0 + 6 * r1 + 1 * r2 + 12 * r3 + 2 * r4 + 1 * r5 + 3 * r6 + 1 * r7 + 7 * r8 + 5 * r9 + 2 * r10 + 1 * r11

theorem cut5_0501 (x : Coord) (h : Valid x) : (1892498 : ℤ) ≤ (-1435 : ℤ) * x 0 + (-1025 : ℤ) * x 1 + (-615 : ℤ) * x 2 + (-230 : ℤ) * x 3 + (32 : ℤ) * x 7 + (9 : ℤ) * x 21 + (205 : ℤ) * x 24 + (205 : ℤ) * x 25 + (615 : ℤ) * x 26 + (938 : ℤ) * x 27 + (1301 : ℤ) * x 28 := by
  have r0 := rank5_0202 x h
  have r1 := rank5_0204 x h
  have r2 := rank5_0207 x h
  have r3 := rank5_0251 x h
  have r4 := rank5_0327 x h
  have r5 := rank5_0453 x h
  have r6 := rank5_0600 x h
  have r7 := rank5_0622 x h
  have r8 := rank5_0808 x h
  have r9 := rank5_0809 x h
  have r10 := rank5_0833 x h
  have r11 := rank5_1060 x h
  linear_combination 4 * r0 + 36 * r1 + 1 * r2 + 4 * r3 + 29 * r4 + 61 * r5 + 8 * r6 + 18 * r7 + 3 * r8 + 15 * r9 + 25 * r10 + 1 * r11

theorem cut5_0502 (x : Coord) (h : Valid x) : (3553773 : ℤ) ≤ (-2715 : ℤ) * x 0 + (-1883 : ℤ) * x 1 + (-1051 : ℤ) * x 2 + (-361 : ℤ) * x 3 + (-240 : ℤ) * x 7 + (278 : ℤ) * x 19 + (-54 : ℤ) * x 21 + (376 : ℤ) * x 25 + (1102 : ℤ) * x 26 + (1929 : ℤ) * x 27 + (2619 : ℤ) * x 28 := by
  have r0 := rank5_0004 x h
  have r1 := rank5_0070 x h
  have r2 := rank5_0109 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank5_0458 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank5_0760 x h
  linear_combination 5 * r0 + 5 * r1 + 5 * r2 + 99 * r3 + 29 * r4 + 142 * r5 + 5 * r6 + 35 * r7 + 91 * r8

theorem cut5_0503 (x : Coord) (h : Valid x) : (3590551 : ℤ) ≤ (-2715 : ℤ) * x 0 + (-1883 : ℤ) * x 1 + (-1193 : ℤ) * x 2 + (-361 : ℤ) * x 3 + (-98 : ℤ) * x 7 + (278 : ℤ) * x 19 + (-196 : ℤ) * x 21 + (376 : ℤ) * x 25 + (1102 : ℤ) * x 26 + (1929 : ℤ) * x 27 + (2761 : ℤ) * x 28 := by
  have r0 := rank5_0004 x h
  have r1 := rank5_0070 x h
  have r2 := rank5_0109 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank5_0760 x h
  linear_combination 5 * r0 + 5 * r1 + 5 * r2 + 99 * r3 + 29 * r4 + 142 * r5 + 5 * r6 + 35 * r7 + 91 * r8

theorem cut5_0504 (x : Coord) (h : Valid x) : (145585 : ℤ) ≤ (-120 : ℤ) * x 0 + (-85 : ℤ) * x 1 + (-43 : ℤ) * x 2 + (-1 : ℤ) * x 3 + (-3 : ℤ) * x 7 + (-6 : ℤ) * x 8 + (23 : ℤ) * x 21 + (11 : ℤ) * x 25 + (36 : ℤ) * x 26 + (73 : ℤ) * x 27 + (115 : ℤ) * x 28 := by
  have r0 := rank5_0006 x h
  have r1 := rank_101 x h
  have r2 := rank5_0176 x h
  have r3 := rank5_0285 x h
  have r4 := rank_120 x h
  have r5 := rank_180 x h
  have r6 := rank5_1055 x h
  linear_combination 5 * r0 + 3 * r1 + 1 * r2 + 1 * r3 + 7 * r4 + 3 * r5 + 1 * r6

theorem cut5_0505 (x : Coord) (h : Valid x) : (1030441 : ℤ) ≤ (-1007 : ℤ) * x 0 + (-659 : ℤ) * x 1 + (-311 : ℤ) * x 2 + (21 : ℤ) * x 3 + (248 : ℤ) * x 4 + (-67 : ℤ) * x 7 + (7 : ℤ) * x 21 + (-34 : ℤ) * x 25 + (274 : ℤ) * x 26 + (590 : ℤ) * x 27 + (938 : ℤ) * x 28 := by
  have r0 := rank5_0008 x h
  have r1 := rank5_0009 x h
  have r2 := rank5_0010 x h
  have r3 := rank5_0011 x h
  have r4 := rank5_0070 x h
  have r5 := rank5_0156 x h
  have r6 := rank5_0201 x h
  have r7 := rank5_0327 x h
  have r8 := rank_139 x h
  have r9 := rank5_0600 x h
  have r10 := rank5_0893 x h
  have r11 := rank5_0949 x h
  linear_combination 5 * r0 + 19 * r1 + 10 * r2 + 3 * r3 + 25 * r4 + 12 * r5 + 16 * r6 + 33 * r7 + 3 * r8 + 32 * r9 + 13 * r10 + 3 * r11

theorem cut5_0506 (x : Coord) (h : Valid x) : (1369724 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (69 : ℤ) * x 7 + (39 : ℤ) * x 17 + (37 : ℤ) * x 21 + (139 : ℤ) * x 25 + (447 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1005 : ℤ) * x 28 := by
  have r0 := rank5_0021 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_148 x h
  have r5 := rank5_0829 x h
  have r6 := rank_176 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 5 * r5 + 29 * r6

theorem cut5_0507 (x : Coord) (h : Valid x) : (1355217 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-144 : ℤ) * x 3 + (64 : ℤ) * x 7 + (5 : ℤ) * x 16 + (95 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0025 x h
  have r1 := rank_097 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_181 x h
  linear_combination 5 * r0 + 31 * r1 + 5 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 29 * r6 + 5 * r7

theorem cut5_0508 (x : Coord) (h : Valid x) : (1920672 : ℤ) ≤ (-1494 : ℤ) * x 0 + (-1056 : ℤ) * x 1 + (-630 : ℤ) * x 2 + (-242 : ℤ) * x 3 + (51 : ℤ) * x 7 + (132 : ℤ) * x 15 + (39 : ℤ) * x 21 + (195 : ℤ) * x 25 + (618 : ℤ) * x 26 + (980 : ℤ) * x 27 + (1407 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank5_0061 x h
  have r2 := rank5_0145 x h
  have r3 := rank5_0241 x h
  have r4 := rank5_0269 x h
  have r5 := rank_127 x h
  have r6 := rank5_0587 x h
  have r7 := rank5_0672 x h
  have r8 := rank5_0705 x h
  have r9 := rank5_0881 x h
  have r10 := rank5_0898 x h
  have r11 := rank5_0899 x h
  have r12 := rank5_0961 x h
  linear_combination 5 * r0 + 6 * r1 + 48 * r2 + 11 * r3 + 11 * r4 + 64 * r5 + 12 * r6 + 11 * r7 + 13 * r8 + 23 * r9 + 3 * r10 + 10 * r11 + 2 * r12

theorem cut5_0509 (x : Coord) (h : Valid x) : (1353482 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-144 : ℤ) * x 3 + (69 : ℤ) * x 7 + (5 : ℤ) * x 15 + (90 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0028 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  have r6 := rank_176 x h
  linear_combination 5 * r0 + 36 * r1 + 11 * r2 + 53 * r3 + 15 * r4 + 29 * r5 + 5 * r6

theorem cut5_0510 (x : Coord) (h : Valid x) : (1191037 : ℤ) ≤ (-923 : ℤ) * x 0 + (-655 : ℤ) * x 1 + (-387 : ℤ) * x 2 + (-119 : ℤ) * x 3 + (34 : ℤ) * x 7 + (-49 : ℤ) * x 14 + (129 : ℤ) * x 21 + (119 : ℤ) * x 25 + (349 : ℤ) * x 26 + (617 : ℤ) * x 27 + (885 : ℤ) * x 28 := by
  have r0 := rank5_0036 x h
  have r1 := rank5_0150 x h
  have r2 := rank5_0169 x h
  have r3 := rank_100 x h
  have r4 := rank_112 x h
  have r5 := rank_113 x h
  have r6 := rank5_0285 x h
  have r7 := rank_121 x h
  have r8 := rank5_0677 x h
  have r9 := rank_175 x h
  have r10 := rank_180 x h
  have r11 := rank5_1055 x h
  linear_combination 5 * r0 + 2 * r1 + 18 * r2 + 11 * r3 + 9 * r4 + 2 * r5 + 5 * r6 + 38 * r7 + 15 * r8 + 9 * r9 + 15 * r10 + 5 * r11

theorem cut5_0511 (x : Coord) (h : Valid x) : (1373677 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-66 : ℤ) * x 7 + (-39 : ℤ) * x 13 + (158 : ℤ) * x 21 + (173 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_119 x h
  have r6 := rank_148 x h
  have r7 := rank5_0937 x h
  linear_combination 5 * r0 + 2 * r1 + 5 * r2 + 29 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 34 * r7

theorem cut5_0512 (x : Coord) (h : Valid x) : (1380461 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (-13 : ℤ) * x 7 + (-39 : ℤ) * x 13 + (158 : ℤ) * x 21 + (173 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_120 x h
  have r6 := rank_148 x h
  have r7 := rank5_0937 x h
  linear_combination 5 * r0 + 2 * r1 + 5 * r2 + 29 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 34 * r7

theorem cut5_0513 (x : Coord) (h : Valid x) : (1387298 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (40 : ℤ) * x 7 + (-39 : ℤ) * x 13 + (158 : ℤ) * x 21 + (173 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_121 x h
  have r6 := rank_148 x h
  have r7 := rank5_0937 x h
  linear_combination 5 * r0 + 2 * r1 + 5 * r2 + 29 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 34 * r7

theorem cut5_0514 (x : Coord) (h : Valid x) : (1366155 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-119 : ℤ) * x 7 + (-5 : ℤ) * x 13 + (-69 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank_148 x h
  have r6 := rank_189 x h
  linear_combination 5 * r0 + 7 * r1 + 29 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 34 * r6

theorem cut5_0515 (x : Coord) (h : Valid x) : (787088 : ℤ) ≤ (-584 : ℤ) * x 0 + (-404 : ℤ) * x 1 + (-226 : ℤ) * x 2 + (-75 : ℤ) * x 3 + (-50 : ℤ) * x 7 + (-44 : ℤ) * x 13 + (-26 : ℤ) * x 21 + (97 : ℤ) * x 25 + (262 : ℤ) * x 26 + (435 : ℤ) * x 27 + (615 : ℤ) * x 28 := by
  have r0 := rank5_0038 x h
  have r1 := rank5_0153 x h
  have r2 := rank5_0263 x h
  have r3 := rank_113 x h
  have r4 := rank5_0483 x h
  have r5 := rank5_0637 x h
  have r6 := rank_142 x h
  have r7 := rank5_0709 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  have r10 := rank5_0978 x h
  have r11 := rank5_1013 x h
  linear_combination 5 * r0 + 20 * r1 + 4 * r2 + 3 * r3 + 29 * r4 + 2 * r5 + 5 * r6 + 4 * r7 + 5 * r8 + 2 * r9 + 4 * r10 + 7 * r11

theorem cut5_0516 (x : Coord) (h : Valid x) : (1367890 : ℤ) ≤ (-1010 : ℤ) * x 0 + (-702 : ℤ) * x 1 + (-394 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (-124 : ℤ) * x 7 + (-5 : ℤ) * x 12 + (-64 : ℤ) * x 21 + (173 : ℤ) * x 25 + (447 : ℤ) * x 26 + (755 : ℤ) * x 27 + (1063 : ℤ) * x 28 := by
  have r0 := rank5_0040 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0483 x h
  have r6 := rank_148 x h
  have r7 := rank_189 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 29 * r2 + 5 * r3 + 11 * r4 + 53 * r5 + 15 * r6 + 29 * r7 + 5 * r8

theorem cut5_0517 (x : Coord) (h : Valid x) : (1878431 : ℤ) ≤ (-1385 : ℤ) * x 0 + (-971 : ℤ) * x 1 + (-576 : ℤ) * x 2 + (-207 : ℤ) * x 3 + (-145 : ℤ) * x 7 + (-62 : ℤ) * x 12 + (221 : ℤ) * x 21 + (207 : ℤ) * x 25 + (562 : ℤ) * x 26 + (971 : ℤ) * x 27 + (1385 : ℤ) * x 28 := by
  have r0 := rank5_0040 x h
  have r1 := rank5_0043 x h
  have r2 := rank5_0051 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank_119 x h
  have r7 := rank5_0748 x h
  have r8 := rank5_0793 x h
  have r9 := rank_180 x h
  have r10 := rank5_1055 x h
  linear_combination 5 * r0 + 5 * r1 + 5 * r2 + 33 * r3 + 10 * r4 + 52 * r5 + 14 * r6 + 45 * r7 + 5 * r8 + 26 * r9 + 7 * r10

theorem cut5_0518 (x : Coord) (h : Valid x) : (1353017 : ℤ) ≤ (-1063 : ℤ) * x 0 + (-755 : ℤ) * x 1 + (-447 : ℤ) * x 2 + (-139 : ℤ) * x 3 + (69 : ℤ) * x 7 + (-5 : ℤ) * x 12 + (95 : ℤ) * x 21 + (139 : ℤ) * x 25 + (394 : ℤ) * x 26 + (702 : ℤ) * x 27 + (1010 : ℤ) * x 28 := by
  have r0 := rank5_0040 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_175 x h
  linear_combination 5 * r0 + 31 * r1 + 5 * r2 + 11 * r3 + 53 * r4 + 15 * r5 + 29 * r6 + 5 * r7

theorem cut5_0519 (x : Coord) (h : Valid x) : (1841017 : ℤ) ≤ (-1439 : ℤ) * x 0 + (-1021 : ℤ) * x 1 + (-603 : ℤ) * x 2 + (-209 : ℤ) * x 3 + (139 : ℤ) * x 7 + (-41 : ℤ) * x 12 + (58 : ℤ) * x 21 + (217 : ℤ) * x 25 + (603 : ℤ) * x 26 + (939 : ℤ) * x 27 + (1357 : ℤ) * x 28 := by
  have r0 := rank5_0041 x h
  have r1 := rank5_0094 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank5_0285 x h
  have r5 := rank_127 x h
  have r6 := rank_158 x h
  have r7 := rank5_0838 x h
  have r8 := rank5_0862 x h
  have r9 := rank_175 x h
  linear_combination 5 * r0 + 8 * r1 + 29 * r2 + 13 * r3 + 7 * r4 + 82 * r5 + 24 * r6 + 7 * r7 + 21 * r8 + 13 * r9


end LeapsInBounds.Proofs.Golomb586Case5Direct
