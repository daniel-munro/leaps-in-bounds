/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank108
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0820 (x : Coord) (h : Valid x) : (1324500 : ℤ) ≤ (-1000 : ℤ) * x 0 + (-694 : ℤ) * x 1 + (-388 : ℤ) * x 2 + (-133 : ℤ) * x 3 + (-127 : ℤ) * x 7 + (37 : ℤ) * x 11 + (34 : ℤ) * x 21 + (138 : ℤ) * x 25 + (439 : ℤ) * x 26 + (694 : ℤ) * x 27 + (1000 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_123 x h
  have r4 := rank_148 x h
  have r5 := rank_173 x h
  have r6 := rank5_0951 x h
  linear_combination 5 * r0 + 37 * r1 + 12 * r2 + 51 * r3 + 15 * r4 + 28 * r5 + 5 * r6

theorem cut5_0821 (x : Coord) (h : Valid x) : (1543925 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-206 : ℤ) * x 3 + (98 : ℤ) * x 7 + (38 : ℤ) * x 10 + (-103 : ℤ) * x 21 + (173 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_094 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_174 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0822 (x : Coord) (h : Valid x) : (1442242 : ℤ) ≤ (-1114 : ℤ) * x 0 + (-790 : ℤ) * x 1 + (-466 : ℤ) * x 2 + (-175 : ℤ) * x 3 + (20 : ℤ) * x 7 + (90 : ℤ) * x 11 + (-62 : ℤ) * x 21 + (142 : ℤ) * x 25 + (466 : ℤ) * x 26 + (790 : ℤ) * x 27 + (1099 : ℤ) * x 28 := by
  have r0 := rank5_0077 x h
  have r1 := rank_098 x h
  have r2 := rank5_0246 x h
  have r3 := rank5_0269 x h
  have r4 := rank_136 x h
  have r5 := rank_139 x h
  have r6 := rank5_0621 x h
  have r7 := rank5_0660 x h
  have r8 := rank_167 x h
  have r9 := rank_174 x h
  have r10 := rank5_0865 x h
  have r11 := rank5_0869 x h
  linear_combination 5 * r0 + 37 * r1 + 9 * r2 + 9 * r3 + 48 * r4 + 1 * r5 + 5 * r6 + 14 * r7 + 1 * r8 + 13 * r9 + 1 * r10 + 19 * r11

theorem cut5_0823 (x : Coord) (h : Valid x) : (907234 : ℤ) ≤ (-711 : ℤ) * x 0 + (-505 : ℤ) * x 1 + (-299 : ℤ) * x 2 + (-103 : ℤ) * x 3 + (43 : ℤ) * x 7 + (65 : ℤ) * x 21 + (44 : ℤ) * x 23 + (93 : ℤ) * x 25 + (263 : ℤ) * x 26 + (452 : ℤ) * x 27 + (658 : ℤ) * x 28 := by
  have r0 := rank5_0084 x h
  have r1 := rank5_0126 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_148 x h
  have r6 := rank_173 x h
  have r7 := rank_181 x h
  linear_combination 5 * r0 + 17 * r1 + 5 * r2 + 7 * r3 + 36 * r4 + 10 * r5 + 18 * r6 + 5 * r7

theorem cut5_0824 (x : Coord) (h : Valid x) : (402018 : ℤ) ≤ (-323 : ℤ) * x 0 + (-225 : ℤ) * x 1 + (-127 : ℤ) * x 2 + (-38 : ℤ) * x 3 + (20 : ℤ) * x 7 + (26 : ℤ) * x 21 + (-20 : ℤ) * x 24 + (38 : ℤ) * x 25 + (127 : ℤ) * x 26 + (212 : ℤ) * x 27 + (310 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0172 x h
  have r4 := rank_113 x h
  have r5 := rank_127 x h
  have r6 := rank_144 x h
  have r7 := rank5_0921 x h
  linear_combination 5 * r0 + 2 * r1 + 3 * r2 + 6 * r3 + 6 * r4 + 13 * r5 + 5 * r6 + 9 * r7

theorem cut5_0825 (x : Coord) (h : Valid x) : (326907 : ℤ) ≤ (-267 : ℤ) * x 0 + (-185 : ℤ) * x 1 + (-103 : ℤ) * x 2 + (-27 : ℤ) * x 3 + (20 : ℤ) * x 7 + (19 : ℤ) * x 21 + (-20 : ℤ) * x 24 + (32 : ℤ) * x 25 + (103 : ℤ) * x 26 + (173 : ℤ) * x 27 + (255 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank5_0172 x h
  have r4 := rank_113 x h
  have r5 := rank_127 x h
  have r6 := rank5_0443 x h
  have r7 := rank_154 x h
  have r8 := rank5_0921 x h
  linear_combination 5 * r0 + 3 * r1 + 2 * r2 + 4 * r3 + 4 * r4 + 7 * r5 + 5 * r6 + 5 * r7 + 6 * r8

theorem cut5_0826 (x : Coord) (h : Valid x) : (2280565 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (122 : ℤ) * x 7 + (-89 : ℤ) * x 15 + (207 : ℤ) * x 21 + (237 : ℤ) * x 25 + (689 : ℤ) * x 26 + (1176 : ℤ) * x 27 + (1690 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0400 x h
  have r5 := rank5_0451 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  linear_combination 5 * r0 + 6 * r1 + 57 * r2 + 18 * r3 + 62 * r4 + 27 * r5 + 5 * r6 + 20 * r7 + 57 * r8

theorem cut5_0827 (x : Coord) (h : Valid x) : (2288563 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (122 : ℤ) * x 7 + (-151 : ℤ) * x 15 + (269 : ℤ) * x 21 + (237 : ℤ) * x 25 + (689 : ℤ) * x 26 + (1176 : ℤ) * x 27 + (1690 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0407 x h
  have r5 := rank5_0451 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  linear_combination 5 * r0 + 6 * r1 + 57 * r2 + 18 * r3 + 62 * r4 + 27 * r5 + 5 * r6 + 20 * r7 + 57 * r8

theorem cut5_0828 (x : Coord) (h : Valid x) : (2296623 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (122 : ℤ) * x 7 + (-151 : ℤ) * x 15 + (207 : ℤ) * x 21 + (237 : ℤ) * x 25 + (751 : ℤ) * x 26 + (1176 : ℤ) * x 27 + (1690 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0450 x h
  have r5 := rank5_0451 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_175 x h
  linear_combination 5 * r0 + 6 * r1 + 57 * r2 + 18 * r3 + 62 * r4 + 27 * r5 + 5 * r6 + 20 * r7 + 57 * r8

theorem cut5_0829 (x : Coord) (h : Valid x) : (2289056 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (122 : ℤ) * x 7 + (-82 : ℤ) * x 10 + (207 : ℤ) * x 21 + (257 : ℤ) * x 25 + (662 : ℤ) * x 26 + (1176 : ℤ) * x 27 + (1690 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_142 x h
  have r6 := rank_146 x h
  have r7 := rank_175 x h
  have r8 := rank_194 x h
  linear_combination 5 * r0 + 6 * r1 + 57 * r2 + 18 * r3 + 89 * r4 + 5 * r5 + 20 * r6 + 37 * r7 + 20 * r8

theorem cut5_0830 (x : Coord) (h : Valid x) : (2281516 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (122 : ℤ) * x 7 + (-62 : ℤ) * x 10 + (207 : ℤ) * x 21 + (237 : ℤ) * x 25 + (662 : ℤ) * x 26 + (1176 : ℤ) * x 27 + (1690 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  linear_combination 5 * r0 + 6 * r1 + 57 * r2 + 18 * r3 + 89 * r4 + 5 * r5 + 20 * r6 + 57 * r7

theorem cut5_0831 (x : Coord) (h : Valid x) : (2322994 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-294 : ℤ) * x 3 + (-62 : ℤ) * x 4 + (122 : ℤ) * x 7 + (207 : ℤ) * x 21 + (294 : ℤ) * x 25 + (662 : ℤ) * x 26 + (1176 : ℤ) * x 27 + (1690 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank_144 x h
  have r6 := rank_148 x h
  have r7 := rank5_0921 x h
  linear_combination 5 * r0 + 6 * r1 + 57 * r2 + 18 * r3 + 89 * r4 + 5 * r5 + 20 * r6 + 57 * r7

theorem cut5_0832 (x : Coord) (h : Valid x) : (2293086 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-237 : ℤ) * x 3 + (122 : ℤ) * x 7 + (-62 : ℤ) * x 10 + (118 : ℤ) * x 21 + (237 : ℤ) * x 25 + (751 : ℤ) * x 26 + (1176 : ℤ) * x 27 + (1690 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_142 x h
  have r6 := rank_148 x h
  have r7 := rank_175 x h
  linear_combination 5 * r0 + 6 * r1 + 57 * r2 + 18 * r3 + 89 * r4 + 5 * r5 + 20 * r6 + 57 * r7

theorem cut5_0833 (x : Coord) (h : Valid x) : (2334564 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-294 : ℤ) * x 3 + (-62 : ℤ) * x 4 + (122 : ℤ) * x 7 + (118 : ℤ) * x 21 + (294 : ℤ) * x 25 + (751 : ℤ) * x 26 + (1176 : ℤ) * x 27 + (1690 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank_144 x h
  have r6 := rank_148 x h
  have r7 := rank5_0921 x h
  linear_combination 5 * r0 + 6 * r1 + 57 * r2 + 18 * r3 + 89 * r4 + 5 * r5 + 20 * r6 + 57 * r7

theorem cut5_0834 (x : Coord) (h : Valid x) : (1202825 : ℤ) ≤ (-939 : ℤ) * x 0 + (-665 : ℤ) * x 1 + (-391 : ℤ) * x 2 + (-144 : ℤ) * x 3 + (32 : ℤ) * x 7 + (30 : ℤ) * x 8 + (82 : ℤ) * x 21 + (117 : ℤ) * x 25 + (362 : ℤ) * x 26 + (631 : ℤ) * x 27 + (885 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_121 x h
  have r5 := rank5_0593 x h
  have r6 := rank5_0623 x h
  have r7 := rank_174 x h
  have r8 := rank_176 x h
  linear_combination 5 * r0 + 11 * r1 + 22 * r2 + 18 * r3 + 29 * r4 + 5 * r5 + 20 * r6 + 5 * r7 + 22 * r8

theorem cut5_0835 (x : Coord) (h : Valid x) : (1526567 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-38 : ℤ) * x 18 + (34 : ℤ) * x 21 + (206 : ℤ) * x 25 + (499 : ℤ) * x 26 + (779 : ℤ) * x 27 + (1125 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_158 x h
  have r5 := rank_185 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0836 (x : Coord) (h : Valid x) : (1543925 : ℤ) ≤ (-1191 : ℤ) * x 0 + (-845 : ℤ) * x 1 + (-499 : ℤ) * x 2 + (-173 : ℤ) * x 3 + (103 : ℤ) * x 7 + (-38 : ℤ) * x 18 + (-98 : ℤ) * x 21 + (206 : ℤ) * x 25 + (499 : ℤ) * x 26 + (845 : ℤ) * x 27 + (1191 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_136 x h
  have r4 := rank_158 x h
  have r5 := rank_185 x h
  linear_combination 5 * r0 + 42 * r1 + 7 * r2 + 66 * r3 + 20 * r4 + 33 * r5

theorem cut5_0837 (x : Coord) (h : Valid x) : (2259006 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-242 : ℤ) * x 3 + (122 : ℤ) * x 7 + (55 : ℤ) * x 20 + (150 : ℤ) * x 21 + (237 : ℤ) * x 25 + (657 : ℤ) * x 26 + (1151 : ℤ) * x 27 + (1665 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank5_0563 x h
  have r5 := rank5_0601 x h
  have r6 := rank_173 x h
  have r7 := rank_174 x h
  linear_combination 5 * r0 + 63 * r1 + 18 * r2 + 89 * r3 + 5 * r4 + 20 * r5 + 52 * r6 + 5 * r7

theorem cut5_0838 (x : Coord) (h : Valid x) : (2259771 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-242 : ℤ) * x 3 + (122 : ℤ) * x 7 + (50 : ℤ) * x 20 + (150 : ℤ) * x 21 + (237 : ℤ) * x 25 + (662 : ℤ) * x 26 + (1151 : ℤ) * x 27 + (1665 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank5_0593 x h
  have r5 := rank5_0601 x h
  have r6 := rank_173 x h
  have r7 := rank_174 x h
  linear_combination 5 * r0 + 63 * r1 + 18 * r2 + 89 * r3 + 5 * r4 + 20 * r5 + 52 * r6 + 5 * r7

theorem cut5_0839 (x : Coord) (h : Valid x) : (2262891 : ℤ) ≤ (-1779 : ℤ) * x 0 + (-1265 : ℤ) * x 1 + (-751 : ℤ) * x 2 + (-242 : ℤ) * x 3 + (122 : ℤ) * x 7 + (30 : ℤ) * x 20 + (150 : ℤ) * x 21 + (237 : ℤ) * x 25 + (662 : ℤ) * x 26 + (1171 : ℤ) * x 27 + (1665 : ℤ) * x 28 := by
  have r0 := rank_095 x h
  have r1 := rank_097 x h
  have r2 := rank_113 x h
  have r3 := rank_121 x h
  have r4 := rank5_0593 x h
  have r5 := rank5_0623 x h
  have r6 := rank_173 x h
  have r7 := rank_174 x h
  linear_combination 5 * r0 + 63 * r1 + 18 * r2 + 89 * r3 + 5 * r4 + 20 * r5 + 52 * r6 + 5 * r7


end LeapsInBounds.Proofs.Golomb586Case5Direct
