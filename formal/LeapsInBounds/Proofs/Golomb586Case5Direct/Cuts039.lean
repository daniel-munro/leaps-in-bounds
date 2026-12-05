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
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank061
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank112
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0780 (x : Coord) (h : Valid x) : (2317904 : ℤ) ≤ (-1700 : ℤ) * x 0 + (-1184 : ℤ) * x 1 + (-754 : ℤ) * x 2 + (-258 : ℤ) * x 3 + (-132 : ℤ) * x 7 + (88 : ℤ) * x 18 + (-118 : ℤ) * x 21 + (243 : ℤ) * x 25 + (759 : ℤ) * x 26 + (1270 : ℤ) * x 27 + (1786 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank5_0412 x h
  have r5 := rank_133 x h
  have r6 := rank_142 x h
  have r7 := rank_144 x h
  have r8 := rank_177 x h
  have r9 := rank5_0893 x h
  have r10 := rank5_0897 x h
  linear_combination 5 * r0 + 4 * r1 + 58 * r2 + 17 * r3 + 5 * r4 + 86 * r5 + 10 * r6 + 15 * r7 + 43 * r8 + 10 * r9 + 5 * r10

theorem cut5_0781 (x : Coord) (h : Valid x) : (820311 : ℤ) ≤ (-630 : ℤ) * x 0 + (-432 : ℤ) * x 1 + (-234 : ℤ) * x 2 + (-83 : ℤ) * x 3 + (35 : ℤ) * x 4 + (-84 : ℤ) * x 7 + (-12 : ℤ) * x 21 + (88 : ℤ) * x 25 + (262 : ℤ) * x 26 + (460 : ℤ) * x 27 + (630 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0201 x h
  have r5 := rank_113 x h
  have r6 := rank5_0458 x h
  have r7 := rank_146 x h
  have r8 := rank5_0949 x h
  linear_combination 5 * r0 + 5 * r1 + 2 * r2 + 13 * r3 + 6 * r4 + 11 * r5 + 28 * r6 + 10 * r7 + 19 * r8

theorem cut5_0782 (x : Coord) (h : Valid x) : (3189160 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-294 : ℤ) * x 7 + (-159 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_101 x h
  have r5 := rank_113 x h
  have r6 := rank5_0483 x h
  have r7 := rank_148 x h
  have r8 := rank_189 x h
  have r9 := rank_191 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 69 * r3 + 10 * r4 + 26 * r5 + 123 * r6 + 35 * r7 + 69 * r8 + 10 * r9

theorem cut5_0783 (x : Coord) (h : Valid x) : (3197076 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-393 : ℤ) * x 3 + (-294 : ℤ) * x 7 + (79 : ℤ) * x 17 + (-46 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2355 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0458 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  have r8 := rank_192 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 26 * r4 + 123 * r5 + 35 * r6 + 10 * r7 + 69 * r8

theorem cut5_0784 (x : Coord) (h : Valid x) : (3228933 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-393 : ℤ) * x 3 + (-171 : ℤ) * x 7 + (79 : ℤ) * x 17 + (-169 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_133 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  have r8 := rank_192 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 26 * r4 + 123 * r5 + 35 * r6 + 10 * r7 + 69 * r8

theorem cut5_0785 (x : Coord) (h : Valid x) : (3261282 : ℤ) ≤ (-2478 : ℤ) * x 0 + (-1760 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-393 : ℤ) * x 3 + (75 : ℤ) * x 7 + (79 : ℤ) * x 17 + (-169 : ℤ) * x 21 + (408 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_148 x h
  have r7 := rank_191 x h
  have r8 := rank_192 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 26 * r4 + 123 * r5 + 35 * r6 + 10 * r7 + 69 * r8

theorem cut5_0786 (x : Coord) (h : Valid x) : (3224357 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-393 : ℤ) * x 3 + (-197 : ℤ) * x 7 + (105 : ℤ) * x 12 + (-195 : ℤ) * x 21 + (434 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1760 : ℤ) * x 27 + (2478 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank5_0349 x h
  have r5 := rank5_0474 x h
  have r6 := rank_133 x h
  have r7 := rank_148 x h
  have r8 := rank_191 x h
  have r9 := rank_192 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 26 * r4 + 79 * r5 + 44 * r6 + 35 * r7 + 10 * r8 + 69 * r9

theorem cut5_0787 (x : Coord) (h : Valid x) : (3144901 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-294 : ℤ) * x 7 + (77 : ℤ) * x 21 + (141 : ℤ) * x 22 + (329 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1611 : ℤ) * x 27 + (2329 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0238 x h
  have r5 := rank5_0239 x h
  have r6 := rank_123 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  have r9 := rank_180 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 16 * r4 + 10 * r5 + 123 * r6 + 35 * r7 + 69 * r8 + 10 * r9

theorem cut5_0788 (x : Coord) (h : Valid x) : (3160645 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-294 : ℤ) * x 7 + (-46 : ℤ) * x 21 + (141 : ℤ) * x 22 + (329 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1734 : ℤ) * x 27 + (2329 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0238 x h
  have r5 := rank5_0239 x h
  have r6 := rank5_0458 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  have r9 := rank_180 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 16 * r4 + 10 * r5 + 123 * r6 + 35 * r7 + 69 * r8 + 10 * r9

theorem cut5_0789 (x : Coord) (h : Valid x) : (3176512 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-919 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-294 : ℤ) * x 7 + (-169 : ℤ) * x 21 + (141 : ℤ) * x 22 + (329 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1734 : ℤ) * x 27 + (2452 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0238 x h
  have r5 := rank5_0239 x h
  have r6 := rank5_0483 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  have r9 := rank_180 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 16 * r4 + 10 * r5 + 123 * r6 + 35 * r7 + 69 * r8 + 10 * r9

theorem cut5_0790 (x : Coord) (h : Valid x) : (3192502 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-324 : ℤ) * x 3 + (-171 : ℤ) * x 7 + (-169 : ℤ) * x 21 + (141 : ℤ) * x 22 + (329 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1734 : ℤ) * x 27 + (2452 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0238 x h
  have r5 := rank5_0239 x h
  have r6 := rank_133 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  have r9 := rank_180 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 16 * r4 + 10 * r5 + 123 * r6 + 35 * r7 + 69 * r8 + 10 * r9

theorem cut5_0791 (x : Coord) (h : Valid x) : (3199894 : ℤ) ≤ (-2355 : ℤ) * x 0 + (-1637 : ℤ) * x 1 + (-1042 : ℤ) * x 2 + (-340 : ℤ) * x 3 + (-171 : ℤ) * x 7 + (-169 : ℤ) * x 21 + (157 : ℤ) * x 22 + (329 : ℤ) * x 25 + (1042 : ℤ) * x 26 + (1734 : ℤ) * x 27 + (2452 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_104 x h
  have r4 := rank5_0239 x h
  have r5 := rank_133 x h
  have r6 := rank_148 x h
  have r7 := rank_177 x h
  have r8 := rank_180 x h
  have r9 := rank_181 x h
  linear_combination 5 * r0 + 5 * r1 + 7 * r2 + 79 * r3 + 26 * r4 + 123 * r5 + 35 * r6 + 53 * r7 + 10 * r8 + 16 * r9

theorem cut5_0792 (x : Coord) (h : Valid x) : (4150440 : ℤ) ≤ (-3045 : ℤ) * x 0 + (-2119 : ℤ) * x 1 + (-1193 : ℤ) * x 2 + (-428 : ℤ) * x 3 + (-539 : ℤ) * x 7 + (171 : ℤ) * x 13 + (-213 : ℤ) * x 21 + (536 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2280 : ℤ) * x 27 + (3196 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0455 x h
  have r6 := rank5_0486 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_189 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 10 * r5 + 151 * r6 + 10 * r7 + 35 * r8 + 103 * r9

theorem cut5_0793 (x : Coord) (h : Valid x) : (4091068 : ℤ) ≤ (-3045 : ℤ) * x 0 + (-2119 : ℤ) * x 1 + (-1193 : ℤ) * x 2 + (-428 : ℤ) * x 3 + (-539 : ℤ) * x 7 + (274 : ℤ) * x 13 + (3 : ℤ) * x 21 + (433 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2167 : ℤ) * x 27 + (3093 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0423 x h
  have r6 := rank5_0486 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 113 * r5 + 48 * r6 + 10 * r7 + 35 * r8 + 103 * r9

theorem cut5_0794 (x : Coord) (h : Valid x) : (4097356 : ℤ) ≤ (-3045 : ℤ) * x 0 + (-2119 : ℤ) * x 1 + (-1241 : ℤ) * x 2 + (-428 : ℤ) * x 3 + (-491 : ℤ) * x 7 + (274 : ℤ) * x 13 + (3 : ℤ) * x 21 + (433 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2167 : ℤ) * x 27 + (3093 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0423 x h
  have r6 := rank5_0487 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 113 * r5 + 48 * r6 + 10 * r7 + 35 * r8 + 103 * r9

theorem cut5_0795 (x : Coord) (h : Valid x) : (4105532 : ℤ) ≤ (-3045 : ℤ) * x 0 + (-2119 : ℤ) * x 1 + (-1193 : ℤ) * x 2 + (-428 : ℤ) * x 3 + (-539 : ℤ) * x 7 + (274 : ℤ) * x 13 + (-110 : ℤ) * x 21 + (433 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2280 : ℤ) * x 27 + (3093 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0455 x h
  have r6 := rank5_0486 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 113 * r5 + 48 * r6 + 10 * r7 + 35 * r8 + 103 * r9

theorem cut5_0796 (x : Coord) (h : Valid x) : (4126397 : ℤ) ≤ (-3045 : ℤ) * x 0 + (-2119 : ℤ) * x 1 + (-1241 : ℤ) * x 2 + (-428 : ℤ) * x 3 + (-491 : ℤ) * x 7 + (274 : ℤ) * x 13 + (-223 : ℤ) * x 21 + (433 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2280 : ℤ) * x 27 + (3206 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0470 x h
  have r6 := rank5_0487 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 113 * r5 + 48 * r6 + 10 * r7 + 35 * r8 + 103 * r9

theorem cut5_0797 (x : Coord) (h : Valid x) : (4141087 : ℤ) ≤ (-3045 : ℤ) * x 0 + (-2119 : ℤ) * x 1 + (-1354 : ℤ) * x 2 + (-428 : ℤ) * x 3 + (-378 : ℤ) * x 7 + (274 : ℤ) * x 13 + (-223 : ℤ) * x 21 + (433 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2280 : ℤ) * x 27 + (3206 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0471 x h
  have r6 := rank5_0487 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 113 * r5 + 48 * r6 + 10 * r7 + 35 * r8 + 103 * r9

theorem cut5_0798 (x : Coord) (h : Valid x) : (4153807 : ℤ) ≤ (-3093 : ℤ) * x 0 + (-2167 : ℤ) * x 1 + (-1354 : ℤ) * x 2 + (-428 : ℤ) * x 3 + (-282 : ℤ) * x 7 + (274 : ℤ) * x 13 + (-223 : ℤ) * x 21 + (433 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2280 : ℤ) * x 27 + (3206 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank5_0471 x h
  have r6 := rank5_0488 x h
  have r7 := rank_142 x h
  have r8 := rank_148 x h
  have r9 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 113 * r5 + 48 * r6 + 10 * r7 + 35 * r8 + 103 * r9

theorem cut5_0799 (x : Coord) (h : Valid x) : (4072492 : ℤ) ≤ (-3045 : ℤ) * x 0 + (-2119 : ℤ) * x 1 + (-1193 : ℤ) * x 2 + (-428 : ℤ) * x 3 + (-378 : ℤ) * x 7 + (113 : ℤ) * x 18 + (99 : ℤ) * x 21 + (433 : ℤ) * x 25 + (1354 : ℤ) * x 26 + (2119 : ℤ) * x 27 + (3045 : ℤ) * x 28 := by
  have r0 := rank_093 x h
  have r1 := rank5_0109 x h
  have r2 := rank_097 x h
  have r3 := rank_098 x h
  have r4 := rank_113 x h
  have r5 := rank_123 x h
  have r6 := rank_142 x h
  have r7 := rank_148 x h
  have r8 := rank_177 x h
  linear_combination 5 * r0 + 5 * r1 + 9 * r2 + 103 * r3 + 32 * r4 + 161 * r5 + 10 * r6 + 35 * r7 + 103 * r8


end LeapsInBounds.Proofs.Golomb586Case5Direct
