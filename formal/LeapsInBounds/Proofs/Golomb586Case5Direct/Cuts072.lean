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
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank039
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank044
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank091
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank100
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank103
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank113
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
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

theorem cut5_1440 (x : Coord) (h : Valid x) : (5720492 : ℤ) ≤ (-4298 : ℤ) * x 0 + (-3002 : ℤ) * x 1 + (-1706 : ℤ) * x 2 + (-567 : ℤ) * x 3 + (-608 : ℤ) * x 7 + (190 : ℤ) * x 10 + (261 : ℤ) * x 21 + (567 : ℤ) * x 25 + (1863 : ℤ) * x 26 + (3002 : ℤ) * x 27 + (4298 : ℤ) * x 28 := by
  have r0 := rank5_0042 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_099 x h
  have r4 := rank_113 x h
  have r5 := rank_115 x h
  have r6 := rank5_0312 x h
  have r7 := rank_123 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  have r10 := rank5_1055 x h
  linear_combination 27 * r0 + 4 * r1 + 102 * r2 + 34 * r3 + 46 * r4 + 27 * r5 + 34 * r6 + 157 * r7 + 81 * r8 + 102 * r9 + 34 * r10

theorem cut5_1441 (x : Coord) (h : Valid x) : (5769783 : ℤ) ≤ (-4455 : ℤ) * x 0 + (-3159 : ℤ) * x 1 + (-1863 : ℤ) * x 2 + (-567 : ℤ) * x 3 + (87 : ℤ) * x 7 + (-326 : ℤ) * x 18 + (608 : ℤ) * x 21 + (669 : ℤ) * x 25 + (1706 : ℤ) * x 26 + (3002 : ℤ) * x 27 + (4298 : ℤ) * x 28 := by
  have r0 := rank5_0047 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0189 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank5_0288 x h
  have r7 := rank_121 x h
  have r8 := rank5_0659 x h
  have r9 := rank_148 x h
  have r10 := rank_187 x h
  have r11 := rank5_1055 x h
  linear_combination 27 * r0 + 4 * r1 + 102 * r2 + 34 * r3 + 46 * r4 + 27 * r5 + 34 * r6 + 157 * r7 + 34 * r8 + 47 * r9 + 102 * r10 + 34 * r11

theorem cut5_1442 (x : Coord) (h : Valid x) : (5758642 : ℤ) ≤ (-4298 : ℤ) * x 0 + (-3159 : ℤ) * x 1 + (-1863 : ℤ) * x 2 + (-567 : ℤ) * x 3 + (-104 : ℤ) * x 7 + (-292 : ℤ) * x 18 + (608 : ℤ) * x 21 + (669 : ℤ) * x 25 + (1706 : ℤ) * x 26 + (3002 : ℤ) * x 27 + (4298 : ℤ) * x 28 := by
  have r0 := rank5_0047 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0189 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank5_0290 x h
  have r7 := rank_120 x h
  have r8 := rank_148 x h
  have r9 := rank_187 x h
  have r10 := rank5_1055 x h
  linear_combination 27 * r0 + 4 * r1 + 102 * r2 + 34 * r3 + 46 * r4 + 27 * r5 + 34 * r6 + 157 * r7 + 81 * r8 + 102 * r9 + 34 * r10

theorem cut5_1443 (x : Coord) (h : Valid x) : (5778895 : ℤ) ≤ (-4455 : ℤ) * x 0 + (-3159 : ℤ) * x 1 + (-1863 : ℤ) * x 2 + (-567 : ℤ) * x 3 + (53 : ℤ) * x 7 + (-292 : ℤ) * x 18 + (608 : ℤ) * x 21 + (669 : ℤ) * x 25 + (1706 : ℤ) * x 26 + (3002 : ℤ) * x 27 + (4298 : ℤ) * x 28 := by
  have r0 := rank5_0047 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0189 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank5_0290 x h
  have r7 := rank_121 x h
  have r8 := rank_148 x h
  have r9 := rank_187 x h
  have r10 := rank5_1055 x h
  linear_combination 27 * r0 + 4 * r1 + 102 * r2 + 34 * r3 + 46 * r4 + 27 * r5 + 34 * r6 + 157 * r7 + 81 * r8 + 102 * r9 + 34 * r10

theorem cut5_1444 (x : Coord) (h : Valid x) : (5902612 : ℤ) ≤ (-4506 : ℤ) * x 0 + (-3106 : ℤ) * x 1 + (-1706 : ℤ) * x 2 + (-511 : ℤ) * x 3 + (-438 : ℤ) * x 7 + (28 : ℤ) * x 21 + (-189 : ℤ) * x 24 + (700 : ℤ) * x 25 + (1911 : ℤ) * x 26 + (3311 : ℤ) * x 27 + (4506 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0115 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank5_0189 x h
  have r5 := rank5_0224 x h
  have r6 := rank_113 x h
  have r7 := rank5_0458 x h
  have r8 := rank_144 x h
  have r9 := rank_189 x h
  have r10 := rank5_0917 x h
  have r11 := rank_194 x h
  linear_combination 27 * r0 + 27 * r1 + 99 * r2 + 4 * r3 + 23 * r4 + 23 * r5 + 80 * r6 + 205 * r7 + 73 * r8 + 23 * r9 + 66 * r10 + 50 * r11

theorem cut5_1445 (x : Coord) (h : Valid x) : (1915827 : ℤ) ≤ (-1536 : ℤ) * x 0 + (-1073 : ℤ) * x 1 + (-609 : ℤ) * x 2 + (-131 : ℤ) * x 3 + (98 : ℤ) * x 7 + (-98 : ℤ) * x 21 + (-108 : ℤ) * x 24 + (196 : ℤ) * x 25 + (609 : ℤ) * x 26 + (1087 : ℤ) * x 27 + (1565 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_138 x h
  have r4 := rank_154 x h
  have r5 := rank5_0910 x h
  have r6 := rank5_0911 x h
  have r7 := rank5_0917 x h
  linear_combination 27 * r0 + 53 * r1 + 22 * r2 + 72 * r3 + 29 * r4 + 14 * r5 + 15 * r6 + 7 * r7

theorem cut5_1446 (x : Coord) (h : Valid x) : (7892785 : ℤ) ≤ (-6157 : ℤ) * x 0 + (-4367 : ℤ) * x 1 + (-2577 : ℤ) * x 2 + (-815 : ℤ) * x 3 + (579 : ℤ) * x 7 + (-460 : ℤ) * x 14 + (364 : ℤ) * x 21 + (1000 : ℤ) * x 25 + (2577 : ℤ) * x 26 + (4033 : ℤ) * x 27 + (5823 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0150 x h
  have r2 := rank_100 x h
  have r3 := rank5_0173 x h
  have r4 := rank_112 x h
  have r5 := rank5_0441 x h
  have r6 := rank_127 x h
  have r7 := rank_161 x h
  have r8 := rank5_0860 x h
  have r9 := rank_191 x h
  have r10 := rank5_0946 x h
  linear_combination 27 * r0 + 105 * r1 + 77 * r2 + 28 * r3 + 49 * r4 + 108 * r5 + 226 * r6 + 108 * r7 + 62 * r8 + 77 * r9 + 28 * r10

theorem cut5_1447 (x : Coord) (h : Valid x) : (3268026 : ℤ) ≤ (-2501 : ℤ) * x 0 + (-1761 : ℤ) * x 1 + (-1021 : ℤ) * x 2 + (-388 : ℤ) * x 3 + (-93 : ℤ) * x 7 + (285 : ℤ) * x 14 + (-166 : ℤ) * x 21 + (380 : ℤ) * x 25 + (1021 : ℤ) * x 26 + (1761 : ℤ) * x 27 + (2483 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_094 x h
  have r2 := rank5_0133 x h
  have r3 := rank5_0148 x h
  have r4 := rank_098 x h
  have r5 := rank5_0242 x h
  have r6 := rank5_0256 x h
  have r7 := rank5_0491 x h
  have r8 := rank5_0492 x h
  have r9 := rank5_0703 x h
  have r10 := rank5_0711 x h
  have r11 := rank_180 x h
  have r12 := rank5_0878 x h
  have r13 := rank5_0922 x h
  linear_combination 27 * r0 + 2 * r1 + 27 * r2 + 20 * r3 + 27 * r4 + 18 * r5 + 19 * r6 + 27 * r7 + 67 * r8 + 22 * r9 + 67 * r10 + 29 * r11 + 8 * r12 + 10 * r13

theorem cut5_1448 (x : Coord) (h : Valid x) : (7931715 : ℤ) ≤ (-6157 : ℤ) * x 0 + (-4367 : ℤ) * x 1 + (-2577 : ℤ) * x 2 + (-923 : ℤ) * x 3 + (517 : ℤ) * x 7 + (-290 : ℤ) * x 14 + (391 : ℤ) * x 21 + (973 : ℤ) * x 25 + (2577 : ℤ) * x 26 + (4033 : ℤ) * x 27 + (5823 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank5_0150 x h
  have r2 := rank_100 x h
  have r3 := rank5_0173 x h
  have r4 := rank_112 x h
  have r5 := rank_127 x h
  have r6 := rank5_0712 x h
  have r7 := rank_173 x h
  have r8 := rank_180 x h
  have r9 := rank_191 x h
  have r10 := rank5_0946 x h
  linear_combination 27 * r0 + 105 * r1 + 77 * r2 + 28 * r3 + 49 * r4 + 334 * r5 + 108 * r6 + 62 * r7 + 27 * r8 + 50 * r9 + 28 * r10

theorem cut5_1449 (x : Coord) (h : Valid x) : (3643300 : ℤ) ≤ (-2665 : ℤ) * x 0 + (-1871 : ℤ) * x 1 + (-1077 : ℤ) * x 2 + (-397 : ℤ) * x 3 + (-115 : ℤ) * x 4 + (-269 : ℤ) * x 7 + (202 : ℤ) * x 21 + (465 : ℤ) * x 25 + (1191 : ℤ) * x 26 + (1871 : ℤ) * x 27 + (2665 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank_101 x h
  have r3 := rank_102 x h
  have r4 := rank_113 x h
  have r5 := rank5_0312 x h
  have r6 := rank_123 x h
  have r7 := rank_144 x h
  have r8 := rank_177 x h
  have r9 := rank_194 x h
  have r10 := rank5_1055 x h
  linear_combination 27 * r0 + 47 * r1 + 4 * r2 + 17 * r3 + 35 * r4 + 17 * r5 + 114 * r6 + 47 * r7 + 4 * r8 + 68 * r9 + 17 * r10

theorem cut5_1450 (x : Coord) (h : Valid x) : (1560617 : ℤ) ≤ (-1295 : ℤ) * x 0 + (-893 : ℤ) * x 1 + (-491 : ℤ) * x 2 + (-94 : ℤ) * x 3 + (63 : ℤ) * x 7 + (93 : ℤ) * x 20 + (49 : ℤ) * x 21 + (145 : ℤ) * x 25 + (471 : ℤ) * x 26 + (789 : ℤ) * x 27 + (1163 : ℤ) * x 28 := by
  have r0 := rank5_0005 x h
  have r1 := rank_097 x h
  have r2 := rank5_0197 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank5_0560 x h
  have r6 := rank5_0563 x h
  have r7 := rank_167 x h
  have r8 := rank_181 x h
  have r9 := rank5_1050 x h
  linear_combination 28 * r0 + 37 * r1 + 5 * r2 + 17 * r3 + 56 * r4 + 5 * r5 + 15 * r6 + 28 * r7 + 5 * r8 + 5 * r9

theorem cut5_1451 (x : Coord) (h : Valid x) : (6557962 : ℤ) ≤ (-4823 : ℤ) * x 0 + (-3420 : ℤ) * x 1 + (-2004 : ℤ) * x 2 + (-720 : ℤ) * x 3 + (-471 : ℤ) * x 7 + (-266 : ℤ) * x 12 + (811 : ℤ) * x 21 + (720 : ℤ) * x 25 + (1967 : ℤ) * x 26 + (3383 : ℤ) * x 27 + (4823 : ℤ) * x 28 := by
  have r0 := rank5_0040 x h
  have r1 := rank5_0051 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank_120 x h
  have r7 := rank5_0748 x h
  have r8 := rank5_0793 x h
  have r9 := rank5_0798 x h
  have r10 := rank_180 x h
  have r11 := rank5_1059 x h
  linear_combination 28 * r0 + 24 * r1 + 4 * r2 + 111 * r3 + 40 * r4 + 185 * r5 + 37 * r6 + 156 * r7 + 20 * r8 + 4 * r9 + 82 * r10 + 29 * r11

theorem cut5_1452 (x : Coord) (h : Valid x) : (7419651 : ℤ) ≤ (-5497 : ℤ) * x 0 + (-3857 : ℤ) * x 1 + (-2323 : ℤ) * x 2 + (-736 : ℤ) * x 3 + (-468 : ℤ) * x 7 + (-371 : ℤ) * x 20 + (373 : ℤ) * x 21 + (831 : ℤ) * x 25 + (2376 : ℤ) * x 26 + (4016 : ℤ) * x 27 + (5656 : ℤ) * x 28 := by
  have r0 := rank5_0045 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_115 x h
  have r6 := rank5_0641 x h
  have r7 := rank5_0649 x h
  have r8 := rank_148 x h
  have r9 := rank_189 x h
  have r10 := rank_191 x h
  have r11 := rank5_1055 x h
  linear_combination 28 * r0 + 43 * r1 + 14 * r2 + 134 * r3 + 157 * r4 + 53 * r5 + 53 * r6 + 106 * r7 + 84 * r8 + 14 * r9 + 81 * r10 + 53 * r11

theorem cut5_1453 (x : Coord) (h : Valid x) : (9946549 : ℤ) ≤ (-7380 : ℤ) * x 0 + (-5108 : ℤ) * x 1 + (-3212 : ℤ) * x 2 + (-940 : ℤ) * x 3 + (-157 : ℤ) * x 7 + (-715 : ℤ) * x 15 + (-308 : ℤ) * x 21 + (1368 : ℤ) * x 25 + (3212 : ℤ) * x 26 + (5484 : ℤ) * x 27 + (7756 : ℤ) * x 28 := by
  have r0 := rank5_0070 x h
  have r1 := rank5_0107 x h
  have r2 := rank_097 x h
  have r3 := rank5_0225 x h
  have r4 := rank5_0260 x h
  have r5 := rank5_0278 x h
  have r6 := rank5_0302 x h
  have r7 := rank5_0353 x h
  have r8 := rank5_0478 x h
  have r9 := rank5_0502 x h
  have r10 := rank5_0503 x h
  have r11 := rank5_0633 x h
  have r12 := rank5_0730 x h
  have r13 := rank_191 x h
  have r14 := rank_198 x h
  linear_combination 28 * r0 + 28 * r1 + 169 * r2 + 45 * r3 + 90 * r4 + 37 * r5 + 37 * r6 + 16 * r7 + 241 * r8 + 8 * r9 + 53 * r10 + 45 * r11 + 143 * r12 + 143 * r13 + 53 * r14

theorem cut5_1454 (x : Coord) (h : Valid x) : (1212449 : ℤ) ≤ (-934 : ℤ) * x 0 + (-656 : ℤ) * x 1 + (-388 : ℤ) * x 2 + (-154 : ℤ) * x 3 + (30 : ℤ) * x 7 + (10 : ℤ) * x 21 + (120 : ℤ) * x 23 + (110 : ℤ) * x 25 + (381 : ℤ) * x 26 + (610 : ℤ) * x 27 + (871 : ℤ) * x 28 := by
  have r0 := rank5_0071 x h
  have r1 := rank5_0120 x h
  have r2 := rank5_0317 x h
  have r3 := rank5_0318 x h
  have r4 := rank_127 x h
  have r5 := rank5_0623 x h
  have r6 := rank_148 x h
  have r7 := rank5_0785 x h
  have r8 := rank5_0825 x h
  have r9 := rank5_0894 x h
  linear_combination 28 * r0 + 7 * r1 + 6 * r2 + 10 * r3 + 39 * r4 + 7 * r5 + 6 * r6 + 10 * r7 + 10 * r8 + 16 * r9

theorem cut5_1455 (x : Coord) (h : Valid x) : (7422871 : ℤ) ≤ (-5497 : ℤ) * x 0 + (-3857 : ℤ) * x 1 + (-2323 : ℤ) * x 2 + (-736 : ℤ) * x 3 + (-468 : ℤ) * x 7 + (-371 : ℤ) * x 20 + (345 : ℤ) * x 21 + (859 : ℤ) * x 25 + (2376 : ℤ) * x 26 + (4016 : ℤ) * x 27 + (5656 : ℤ) * x 28 := by
  have r0 := rank5_0108 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_113 x h
  have r5 := rank_115 x h
  have r6 := rank5_0641 x h
  have r7 := rank5_0649 x h
  have r8 := rank_148 x h
  have r9 := rank_189 x h
  have r10 := rank_191 x h
  have r11 := rank5_1055 x h
  linear_combination 28 * r0 + 43 * r1 + 14 * r2 + 134 * r3 + 157 * r4 + 53 * r5 + 53 * r6 + 106 * r7 + 84 * r8 + 14 * r9 + 81 * r10 + 53 * r11

theorem cut5_1456 (x : Coord) (h : Valid x) : (1658360 : ℤ) ≤ (-1240 : ℤ) * x 0 + (-868 : ℤ) * x 1 + (-556 : ℤ) * x 2 + (-195 : ℤ) * x 3 + (-68 : ℤ) * x 7 + (92 : ℤ) * x 21 + (173 : ℤ) * x 22 + (186 : ℤ) * x 25 + (504 : ℤ) * x 26 + (801 : ℤ) * x 27 + (1171 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank5_0182 x h
  have r2 := rank5_0194 x h
  have r3 := rank5_0232 x h
  have r4 := rank5_0233 x h
  have r5 := rank_127 x h
  have r6 := rank5_0561 x h
  have r7 := rank5_0585 x h
  have r8 := rank5_0618 x h
  have r9 := rank5_0796 x h
  have r10 := rank5_0804 x h
  have r11 := rank_181 x h
  have r12 := rank5_1028 x h
  linear_combination 28 * r0 + 16 * r1 + 2 * r2 + 51 * r3 + 1 * r4 + 12 * r5 + 2 * r6 + 6 * r7 + 2 * r8 + 54 * r9 + 1 * r10 + 9 * r11 + 2 * r12

theorem cut5_1457 (x : Coord) (h : Valid x) : (8514561 : ℤ) ≤ (-6345 : ℤ) * x 0 + (-4421 : ℤ) * x 1 + (-2497 : ℤ) * x 2 + (-857 : ℤ) * x 3 + (-921 : ℤ) * x 7 + (134 : ℤ) * x 14 + (410 : ℤ) * x 21 + (950 : ℤ) * x 25 + (2781 : ℤ) * x 26 + (4421 : ℤ) * x 27 + (6345 : ℤ) * x 28 := by
  have r0 := rank5_0031 x h
  have r1 := rank5_0045 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_101 x h
  have r5 := rank_113 x h
  have r6 := rank_115 x h
  have r7 := rank_123 x h
  have r8 := rank_150 x h
  have r9 := rank_177 x h
  have r10 := rank_191 x h
  have r11 := rank5_1055 x h
  linear_combination 29 * r0 + 6 * r1 + 14 * r2 + 87 * r3 + 122 * r4 + 77 * r5 + 29 * r6 + 284 * r7 + 105 * r8 + 87 * r9 + 93 * r10 + 29 * r11

theorem cut5_1458 (x : Coord) (h : Valid x) : (3037788 : ℤ) ≤ (-2363 : ℤ) * x 0 + (-1663 : ℤ) * x 1 + (-963 : ℤ) * x 2 + (-283 : ℤ) * x 3 + (209 : ℤ) * x 7 + (-248 : ℤ) * x 14 + (-29 : ℤ) * x 21 + (398 : ℤ) * x 25 + (963 : ℤ) * x 26 + (1663 : ℤ) * x 27 + (2316 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank5_0149 x h
  have r2 := rank5_0150 x h
  have r3 := rank_097 x h
  have r4 := rank_100 x h
  have r5 := rank_112 x h
  have r6 := rank5_0457 x h
  have r7 := rank5_0497 x h
  have r8 := rank5_0543 x h
  have r9 := rank_161 x h
  have r10 := rank5_0718 x h
  have r11 := rank_189 x h
  have r12 := rank_191 x h
  linear_combination 29 * r0 + 29 * r1 + 19 * r2 + 8 * r3 + 17 * r4 + 17 * r5 + 47 * r6 + 49 * r7 + 20 * r8 + 47 * r9 + 20 * r10 + 31 * r11 + 17 * r12

theorem cut5_1459 (x : Coord) (h : Valid x) : (3546837 : ℤ) ≤ (-2757 : ℤ) * x 0 + (-1879 : ℤ) * x 1 + (-1114 : ℤ) * x 2 + (-302 : ℤ) * x 3 + (203 : ℤ) * x 4 + (-265 : ℤ) * x 7 + (-206 : ℤ) * x 21 + (344 : ℤ) * x 25 + (1114 : ℤ) * x 26 + (1992 : ℤ) * x 27 + (2870 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank5_0201 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_146 x h
  have r7 := rank_198 x h
  have r8 := rank5_0949 x h
  linear_combination 29 * r0 + 29 * r1 + 9 * r2 + 79 * r3 + 56 * r4 + 113 * r5 + 45 * r6 + 13 * r7 + 66 * r8


end LeapsInBounds.Proofs.Golomb586Case5Direct
