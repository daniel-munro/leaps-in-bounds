/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank106
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank114
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0000 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have r0 := rank5_0000 x h
  linear_combination 1 * r0

theorem cut5_0001 (x : Coord) (h : Valid x) : (35645 : ℤ) ≤ (-29 : ℤ) * x 0 + (-19 : ℤ) * x 1 + (-9 : ℤ) * x 2 + (-1 : ℤ) * x 3 + (-5 : ℤ) * x 7 + (1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (4 : ℤ) * x 25 + (11 : ℤ) * x 26 + (18 : ℤ) * x 27 + (28 : ℤ) * x 28 := by
  have r0 := rank5_0000 x h
  have r1 := rank_098 x h
  have r2 := rank_123 x h
  have r3 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 2 * r2 + 1 * r3

theorem cut5_0002 (x : Coord) (h : Valid x) : (36159 : ℤ) ≤ (-29 : ℤ) * x 0 + (-19 : ℤ) * x 1 + (-9 : ℤ) * x 2 + (-1 : ℤ) * x 3 + (-5 : ℤ) * x 7 + (1 : ℤ) * x 20 + (-3 : ℤ) * x 21 + (4 : ℤ) * x 25 + (11 : ℤ) * x 26 + (20 : ℤ) * x 27 + (30 : ℤ) * x 28 := by
  have r0 := rank5_0000 x h
  have r1 := rank_098 x h
  have r2 := rank5_0483 x h
  have r3 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 2 * r2 + 1 * r3

theorem cut5_0003 (x : Coord) (h : Valid x) : (36419 : ℤ) ≤ (-29 : ℤ) * x 0 + (-19 : ℤ) * x 1 + (-11 : ℤ) * x 2 + (-1 : ℤ) * x 3 + (-3 : ℤ) * x 7 + (1 : ℤ) * x 20 + (-3 : ℤ) * x 21 + (4 : ℤ) * x 25 + (11 : ℤ) * x 26 + (20 : ℤ) * x 27 + (30 : ℤ) * x 28 := by
  have r0 := rank5_0000 x h
  have r1 := rank_098 x h
  have r2 := rank_133 x h
  have r3 := rank_189 x h
  linear_combination 1 * r0 + 1 * r1 + 2 * r2 + 1 * r3

theorem cut5_0004 (x : Coord) (h : Valid x) : (1068752 : ℤ) ≤ (-816 : ℤ) * x 0 + (-578 : ℤ) * x 1 + (-350 : ℤ) * x 2 + (-112 : ℤ) * x 3 + (-72 : ℤ) * x 7 + (85 : ℤ) * x 9 + (43 : ℤ) * x 21 + (117 : ℤ) * x 25 + (350 : ℤ) * x 26 + (549 : ℤ) * x 27 + (784 : ℤ) * x 28 := by
  have r0 := rank5_0001 x h
  have r1 := rank5_0070 x h
  have r2 := rank5_0138 x h
  have r3 := rank_097 x h
  have r4 := rank_098 x h
  have r5 := rank_113 x h
  have r6 := rank_115 x h
  have r7 := rank_133 x h
  have r8 := rank_137 x h
  have r9 := rank_163 x h
  have r10 := rank_165 x h
  have r11 := rank_169 x h
  have r12 := rank_198 x h
  have r13 := rank5_1053 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 21 * r3 + 7 * r4 + 32 * r5 + 1 * r6 + 7 * r7 + 3 * r8 + 1 * r9 + 37 * r10 + 3 * r11 + 3 * r12 + 1 * r13

theorem cut5_0005 (x : Coord) (h : Valid x) : (1442501 : ℤ) ≤ (-1100 : ℤ) * x 0 + (-780 : ℤ) * x 1 + (-473 : ℤ) * x 2 + (-153 : ℤ) * x 3 + (-95 : ℤ) * x 7 + (113 : ℤ) * x 9 + (60 : ℤ) * x 21 + (159 : ℤ) * x 25 + (473 : ℤ) * x 26 + (740 : ℤ) * x 27 + (1056 : ℤ) * x 28 := by
  have r0 := rank5_0001 x h
  have r1 := rank5_0070 x h
  have r2 := rank5_0138 x h
  have r3 := rank_097 x h
  have r4 := rank_098 x h
  have r5 := rank5_0198 x h
  have r6 := rank_113 x h
  have r7 := rank_133 x h
  have r8 := rank_137 x h
  have r9 := rank_165 x h
  have r10 := rank_169 x h
  have r11 := rank_191 x h
  have r12 := rank_198 x h
  have r13 := rank5_1053 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 29 * r3 + 8 * r4 + 1 * r5 + 45 * r6 + 10 * r7 + 3 * r8 + 52 * r9 + 4 * r10 + 1 * r11 + 3 * r12 + 1 * r13

theorem cut5_0006 (x : Coord) (h : Valid x) : (95692 : ℤ) ≤ (-77 : ℤ) * x 0 + (-53 : ℤ) * x 1 + (-30 : ℤ) * x 2 + (-6 : ℤ) * x 3 + (9 : ℤ) * x 7 + (-9 : ℤ) * x 8 + (3 : ℤ) * x 21 + (11 : ℤ) * x 25 + (30 : ℤ) * x 26 + (49 : ℤ) * x 27 + (73 : ℤ) * x 28 := by
  have r0 := rank5_0001 x h
  have r1 := rank5_0099 x h
  have r2 := rank5_0156 x h
  have r3 := rank_127 x h
  have r4 := rank5_0541 x h
  have r5 := rank5_0716 x h
  have r6 := rank_173 x h
  have r7 := rank_177 x h
  linear_combination 1 * r0 + 1 * r1 + 2 * r2 + 4 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7

theorem cut5_0007 (x : Coord) (h : Valid x) : (410203 : ℤ) ≤ (-299 : ℤ) * x 0 + (-207 : ℤ) * x 1 + (-134 : ℤ) * x 2 + (-42 : ℤ) * x 3 + (-25 : ℤ) * x 7 + (-39 : ℤ) * x 19 + (26 : ℤ) * x 21 + (44 : ℤ) * x 25 + (134 : ℤ) * x 26 + (225 : ℤ) * x 27 + (317 : ℤ) * x 28 := by
  have r0 := rank5_0005 x h
  have r1 := rank5_0044 x h
  have r2 := rank5_0136 x h
  have r3 := rank5_0156 x h
  have r4 := rank_097 x h
  have r5 := rank_113 x h
  have r6 := rank_171 x h
  linear_combination 1 * r0 + 1 * r1 + 3 * r2 + 1 * r3 + 6 * r4 + 15 * r5 + 19 * r6

theorem cut5_0008 (x : Coord) (h : Valid x) : (851068 : ℤ) ≤ (-626 : ℤ) * x 0 + (-436 : ℤ) * x 1 + (-278 : ℤ) * x 2 + (-88 : ℤ) * x 3 + (-34 : ℤ) * x 7 + (-68 : ℤ) * x 19 + (33 : ℤ) * x 21 + (95 : ℤ) * x 25 + (278 : ℤ) * x 26 + (467 : ℤ) * x 27 + (657 : ℤ) * x 28 := by
  have r0 := rank5_0005 x h
  have r1 := rank5_0113 x h
  have r2 := rank5_0156 x h
  have r3 := rank_097 x h
  have r4 := rank_113 x h
  have r5 := rank_136 x h
  have r6 := rank_139 x h
  have r7 := rank_171 x h
  have r8 := rank_189 x h
  have r9 := rank5_0917 x h
  have r10 := rank_194 x h
  linear_combination 1 * r0 + 1 * r1 + 1 * r2 + 22 * r3 + 26 * r4 + 5 * r5 + 3 * r6 + 32 * r7 + 1 * r8 + 2 * r9 + 1 * r10

theorem cut5_0009 (x : Coord) (h : Valid x) : (665459 : ℤ) ≤ (-483 : ℤ) * x 0 + (-335 : ℤ) * x 1 + (-218 : ℤ) * x 2 + (-70 : ℤ) * x 3 + (-41 : ℤ) * x 7 + (-59 : ℤ) * x 19 + (36 : ℤ) * x 21 + (74 : ℤ) * x 25 + (218 : ℤ) * x 26 + (365 : ℤ) * x 27 + (513 : ℤ) * x 28 := by
  have r0 := rank5_0005 x h
  have r1 := rank5_0113 x h
  have r2 := rank5_0136 x h
  have r3 := rank5_0156 x h
  have r4 := rank_097 x h
  have r5 := rank_113 x h
  have r6 := rank_133 x h
  have r7 := rank_171 x h
  have r8 := rank_191 x h
  linear_combination 1 * r0 + 1 * r1 + 3 * r2 + 1 * r3 + 13 * r4 + 23 * r5 + 2 * r6 + 29 * r7 + 1 * r8

theorem cut5_0010 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have r0 := rank5_0006 x h
  linear_combination 1 * r0

theorem cut5_0011 (x : Coord) (h : Valid x) : (35722 : ℤ) ≤ (-31 : ℤ) * x 0 + (-21 : ℤ) * x 1 + (-11 : ℤ) * x 2 + (-1 : ℤ) * x 3 + (3 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (4 : ℤ) * x 21 + (3 : ℤ) * x 25 + (9 : ℤ) * x 26 + (18 : ℤ) * x 27 + (28 : ℤ) * x 28 := by
  have r0 := rank5_0006 x h
  have r1 := rank_097 x h
  have r2 := rank_121 x h
  have r3 := rank_173 x h
  linear_combination 1 * r0 + 1 * r1 + 2 * r2 + 1 * r3

theorem cut5_0012 (x : Coord) (h : Valid x) : (35982 : ℤ) ≤ (-31 : ℤ) * x 0 + (-21 : ℤ) * x 1 + (-11 : ℤ) * x 2 + (-1 : ℤ) * x 3 + (3 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (2 : ℤ) * x 21 + (3 : ℤ) * x 25 + (11 : ℤ) * x 26 + (18 : ℤ) * x 27 + (28 : ℤ) * x 28 := by
  have r0 := rank5_0006 x h
  have r1 := rank_097 x h
  have r2 := rank_127 x h
  have r3 := rank_173 x h
  linear_combination 1 * r0 + 1 * r1 + 2 * r2 + 1 * r3

theorem cut5_0013 (x : Coord) (h : Valid x) : (36159 : ℤ) ≤ (-31 : ℤ) * x 0 + (-21 : ℤ) * x 1 + (-11 : ℤ) * x 2 + (-2 : ℤ) * x 3 + (3 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (5 : ℤ) * x 21 + (3 : ℤ) * x 25 + (9 : ℤ) * x 26 + (18 : ℤ) * x 27 + (28 : ℤ) * x 28 := by
  have r0 := rank5_0006 x h
  have r1 := rank_100 x h
  have r2 := rank_121 x h
  have r3 := rank_176 x h
  linear_combination 1 * r0 + 1 * r1 + 2 * r2 + 1 * r3

theorem cut5_0014 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 24 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have r0 := rank5_0007 x h
  linear_combination 1 * r0

theorem cut5_0015 (x : Coord) (h : Valid x) : (1169024 : ℤ) ≤ (-888 : ℤ) * x 0 + (-630 : ℤ) * x 1 + (-384 : ℤ) * x 2 + (-126 : ℤ) * x 3 + (-79 : ℤ) * x 7 + (91 : ℤ) * x 9 + (44 : ℤ) * x 21 + (130 : ℤ) * x 25 + (384 : ℤ) * x 26 + (602 : ℤ) * x 27 + (856 : ℤ) * x 28 := by
  have r0 := rank5_0018 x h
  have r1 := rank_097 x h
  have r2 := rank_098 x h
  have r3 := rank_113 x h
  have r4 := rank_115 x h
  have r5 := rank_133 x h
  have r6 := rank_137 x h
  have r7 := rank_163 x h
  have r8 := rank_165 x h
  have r9 := rank_169 x h
  have r10 := rank_191 x h
  have r11 := rank_198 x h
  have r12 := rank5_1053 x h
  linear_combination 1 * r0 + 23 * r1 + 9 * r2 + 34 * r3 + 1 * r4 + 9 * r5 + 3 * r6 + 1 * r7 + 39 * r8 + 4 * r9 + 1 * r10 + 3 * r11 + 1 * r12

theorem cut5_0016 (x : Coord) (h : Valid x) : (622279 : ℤ) ≤ (-458 : ℤ) * x 0 + (-320 : ℤ) * x 1 + (-204 : ℤ) * x 2 + (-69 : ℤ) * x 3 + (-21 : ℤ) * x 7 + (-49 : ℤ) * x 19 + (40 : ℤ) * x 21 + (69 : ℤ) * x 25 + (204 : ℤ) * x 26 + (335 : ℤ) * x 27 + (473 : ℤ) * x 28 := by
  have r0 := rank5_0019 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank_127 x h
  have r5 := rank5_0453 x h
  have r6 := rank_171 x h
  have r7 := rank_180 x h
  have r8 := rank5_0921 x h
  linear_combination 1 * r0 + 13 * r1 + 4 * r2 + 18 * r3 + 4 * r4 + 3 * r5 + 22 * r6 + 1 * r7 + 3 * r8

theorem cut5_0017 (x : Coord) (h : Valid x) : (876279 : ℤ) ≤ (-644 : ℤ) * x 0 + (-450 : ℤ) * x 1 + (-288 : ℤ) * x 2 + (-94 : ℤ) * x 3 + (-36 : ℤ) * x 7 + (-71 : ℤ) * x 19 + (64 : ℤ) * x 21 + (94 : ℤ) * x 25 + (283 : ℤ) * x 26 + (474 : ℤ) * x 27 + (668 : ℤ) * x 28 := by
  have r0 := rank5_0019 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank_121 x h
  have r6 := rank5_0453 x h
  have r7 := rank5_0853 x h
  have r8 := rank_171 x h
  have r9 := rank_180 x h
  have r10 := rank5_0876 x h
  have r11 := rank5_1051 x h
  linear_combination 1 * r0 + 19 * r1 + 5 * r2 + 26 * r3 + 1 * r4 + 5 * r5 + 3 * r6 + 1 * r7 + 31 * r8 + 1 * r9 + 3 * r10 + 1 * r11

theorem cut5_0018 (x : Coord) (h : Valid x) : (876929 : ℤ) ≤ (-644 : ℤ) * x 0 + (-450 : ℤ) * x 1 + (-288 : ℤ) * x 2 + (-94 : ℤ) * x 3 + (-36 : ℤ) * x 7 + (-71 : ℤ) * x 19 + (59 : ℤ) * x 21 + (94 : ℤ) * x 25 + (288 : ℤ) * x 26 + (474 : ℤ) * x 27 + (668 : ℤ) * x 28 := by
  have r0 := rank5_0019 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank_127 x h
  have r6 := rank5_0453 x h
  have r7 := rank5_0853 x h
  have r8 := rank_171 x h
  have r9 := rank_180 x h
  have r10 := rank5_0876 x h
  have r11 := rank5_1051 x h
  linear_combination 1 * r0 + 19 * r1 + 5 * r2 + 26 * r3 + 1 * r4 + 5 * r5 + 3 * r6 + 1 * r7 + 31 * r8 + 1 * r9 + 3 * r10 + 1 * r11

theorem cut5_0019 (x : Coord) (h : Valid x) : (1457293 : ℤ) ≤ (-1072 : ℤ) * x 0 + (-750 : ℤ) * x 1 + (-480 : ℤ) * x 2 + (-162 : ℤ) * x 3 + (-52 : ℤ) * x 7 + (-111 : ℤ) * x 19 + (111 : ℤ) * x 21 + (158 : ℤ) * x 25 + (464 : ℤ) * x 26 + (786 : ℤ) * x 27 + (1108 : ℤ) * x 28 := by
  have r0 := rank5_0019 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank_121 x h
  have r6 := rank5_0409 x h
  have r7 := rank5_0853 x h
  have r8 := rank_171 x h
  have r9 := rank_175 x h
  have r10 := rank_181 x h
  have r11 := rank5_0877 x h
  have r12 := rank5_1051 x h
  linear_combination 1 * r0 + 31 * r1 + 9 * r2 + 42 * r3 + 1 * r4 + 13 * r5 + 3 * r6 + 1 * r7 + 51 * r8 + 4 * r9 + 1 * r10 + 3 * r11 + 1 * r12


end LeapsInBounds.Proofs.Golomb586Case5Direct
