/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank086
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank087
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank094
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank099
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0760 (x : Coord) (h : Valid x) : (1546605 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (37 : ℤ) * x 7 + (66 : ℤ) * x 13 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0488 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0761 (x : Coord) (h : Valid x) : (1546605 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-66 : ℤ) * x 15 + (-37 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0502 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0762 (x : Coord) (h : Valid x) : (1546605 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-66 : ℤ) * x 20 + (-103 : ℤ) * x 21 + (239 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank5_0527 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0763 (x : Coord) (h : Valid x) : (1527373 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (96 : ℤ) * x 7 + (40 : ℤ) * x 12 + (-103 : ℤ) * x 21 + (153 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1178 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_115 x h
  have r3 := rank_136 x h
  have r4 := rank_149 x h
  have r5 := rank5_0822 x h
  have r6 := rank5_0854 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 13 * r5 + 20 * r6

theorem cut5_0764 (x : Coord) (h : Valid x) : (1527073 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (96 : ℤ) * x 7 + (40 : ℤ) * x 12 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1158 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_115 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank5_0822 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0765 (x : Coord) (h : Valid x) : (1538590 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (96 : ℤ) * x 7 + (7 : ℤ) * x 12 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_115 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0766 (x : Coord) (h : Valid x) : (1531390 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-40 : ℤ) * x 16 + (-70 : ℤ) * x 21 + (186 : ℤ) * x 25 + (499 : ℤ) * x 26 + (832 : ℤ) * x 27 + (1178 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank5_0435 x h
  have r4 := rank_136 x h
  have r5 := rank_157 x h
  have r6 := rank5_0859 x h
  have r7 := rank_189 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 13 * r3 + 53 * r4 + 20 * r5 + 20 * r6 + 13 * r7

theorem cut5_0767 (x : Coord) (h : Valid x) : (1514552 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-27 : ℤ) * x 16 + (36 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_127 x h
  have r4 := rank_157 x h
  have r5 := rank5_0859 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 20 * r5 + 13 * r6

theorem cut5_0768 (x : Coord) (h : Valid x) : (1531910 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-27 : ℤ) * x 16 + (-96 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank5_0285 x h
  have r3 := rank_136 x h
  have r4 := rank_157 x h
  have r5 := rank5_0859 x h
  have r6 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 20 * r5 + 13 * r6

theorem cut5_0769 (x : Coord) (h : Valid x) : (1541355 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (61 : ℤ) * x 7 + (42 : ℤ) * x 11 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0770 (x : Coord) (h : Valid x) : (1523997 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-42 : ℤ) * x 17 + (71 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0771 (x : Coord) (h : Valid x) : (1541355 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-42 : ℤ) * x 17 + (-61 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_100 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0772 (x : Coord) (h : Valid x) : (1541355 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-103 : ℤ) * x 21 + (-42 : ℤ) * x 22 + (215 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0210 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0773 (x : Coord) (h : Valid x) : (2779962 : ℤ) ≤ (-1979 : ℤ) * x 0 + (-1357 : ℤ) * x 1 + (-788 : ℤ) * x 2 + (-309 : ℤ) * x 3 + (-345 : ℤ) * x 6 + (-143 : ℤ) * x 7 + (143 : ℤ) * x 21 + (363 : ℤ) * x 25 + (897 : ℤ) * x 26 + (1448 : ℤ) * x 27 + (2070 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank5_0158 x h
  have r2 := rank5_0229 x h
  have r3 := rank5_0265 x h
  have r4 := rank5_0576 x h
  have r5 := rank5_0592 x h
  have r6 := rank_148 x h
  have r7 := rank5_0748 x h
  have r8 := rank5_0759 x h
  have r9 := rank5_0796 x h
  have r10 := rank_191 x h
  linear_combination 5 * r0 + 54 * r1 + 18 * r2 + 91 * r3 + 18 * r4 + 18 * r5 + 2 * r6 + 18 * r7 + 16 * r8 + 35 * r9 + 36 * r10

theorem cut5_0774 (x : Coord) (h : Valid x) : (3458431 : ℤ) ≤ (-2647 : ℤ) * x 0 + (-1885 : ℤ) * x 1 + (-1123 : ℤ) * x 2 + (-361 : ℤ) * x 3 + (211 : ℤ) * x 7 + (-220 : ℤ) * x 15 + (-50 : ℤ) * x 21 + (420 : ℤ) * x 25 + (1123 : ℤ) * x 26 + (1885 : ℤ) * x 27 + (2647 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0261 x h
  have r4 := rank5_0499 x h
  have r5 := rank5_0502 x h
  have r6 := rank5_0646 x h
  have r7 := rank_157 x h
  have r8 := rank_173 x h
  have r9 := rank_185 x h
  have r10 := rank_191 x h
  linear_combination 5 * r0 + 75 * r1 + 19 * r2 + 19 * r3 + 39 * r4 + 103 * r5 + 20 * r6 + 20 * r7 + 42 * r8 + 20 * r9 + 19 * r10

theorem cut5_0775 (x : Coord) (h : Valid x) : (3149091 : ℤ) ≤ (-2423 : ℤ) * x 0 + (-1725 : ℤ) * x 1 + (-1027 : ℤ) * x 2 + (-349 : ℤ) * x 3 + (219 : ℤ) * x 7 + (-40 : ℤ) * x 10 + (-219 : ℤ) * x 21 + (389 : ℤ) * x 25 + (1027 : ℤ) * x 26 + (1725 : ℤ) * x 27 + (2423 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_138 x h
  have r5 := rank5_0693 x h
  have r6 := rank5_0699 x h
  have r7 := rank_173 x h
  have r8 := rank_185 x h
  linear_combination 5 * r0 + 86 * r1 + 11 * r2 + 118 * r3 + 20 * r4 + 20 * r5 + 20 * r6 + 49 * r7 + 20 * r8

theorem cut5_0776 (x : Coord) (h : Valid x) : (3149091 : ℤ) ≤ (-2423 : ℤ) * x 0 + (-1725 : ℤ) * x 1 + (-1027 : ℤ) * x 2 + (-389 : ℤ) * x 3 + (219 : ℤ) * x 7 + (40 : ℤ) * x 18 + (-219 : ℤ) * x 21 + (349 : ℤ) * x 25 + (1027 : ℤ) * x 26 + (1725 : ℤ) * x 27 + (2423 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_139 x h
  have r5 := rank_143 x h
  have r6 := rank_155 x h
  have r7 := rank_173 x h
  have r8 := rank_174 x h
  linear_combination 5 * r0 + 86 * r1 + 11 * r2 + 118 * r3 + 20 * r4 + 20 * r5 + 20 * r6 + 49 * r7 + 20 * r8

theorem cut5_0777 (x : Coord) (h : Valid x) : (3375015 : ℤ) ≤ (-2647 : ℤ) * x 0 + (-1885 : ℤ) * x 1 + (-1123 : ℤ) * x 2 + (-401 : ℤ) * x 3 + (192 : ℤ) * x 7 + (120 : ℤ) * x 12 + (73 : ℤ) * x 21 + (361 : ℤ) * x 25 + (1123 : ℤ) * x 26 + (1743 : ℤ) * x 27 + (2444 : ℤ) * x 28 := by
  have r0 := rank_092 x h
  have r1 := rank_097 x h
  have r2 := rank_115 x h
  have r3 := rank_127 x h
  have r4 := rank5_0630 x h
  have r5 := rank_149 x h
  have r6 := rank5_0822 x h
  have r7 := rank5_0855 x h
  linear_combination 5 * r0 + 94 * r1 + 19 * r2 + 142 * r3 + 20 * r4 + 20 * r5 + 61 * r6 + 20 * r7

theorem cut5_0778 (x : Coord) (h : Valid x) : (1538117 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-178 : ℤ) * x 3 + (5 : ℤ) * x 5 + (103 : ℤ) * x 7 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank5_0073 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_173 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0779 (x : Coord) (h : Valid x) : (686430 : ℤ) ≤ (-504 : ℤ) * x 0 + (-350 : ℤ) * x 1 + (-207 : ℤ) * x 2 + (-73 : ℤ) * x 3 + (-74 : ℤ) * x 7 + (26 : ℤ) * x 21 + (16 : ℤ) * x 23 + (85 : ℤ) * x 25 + (227 : ℤ) * x 26 + (350 : ℤ) * x 27 + (504 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_101 x h
  have r4 := rank_115 x h
  have r5 := rank_123 x h
  have r6 := rank_148 x h
  have r7 := rank5_0793 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 7 * r2 + 5 * r3 + 11 * r4 + 20 * r5 + 4 * r6 + 11 * r7 + 7 * r8 + 5 * r9


end LeapsInBounds.Proofs.Golomb586Case5Direct
