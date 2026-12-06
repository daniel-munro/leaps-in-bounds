/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank084
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank088
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank089
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank090
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank092
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank093
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank095
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank096
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank097
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank098
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank102
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank105
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank107
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank109
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank110
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank111
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank115
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank118
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank119
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank120
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank123
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank125
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank126
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Rank131
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem cut5_0920 (x : Coord) (h : Valid x) : (1761763 : ℤ) ≤ (-1300 : ℤ) * x 0 + (-960 : ℤ) * x 1 + (-576 : ℤ) * x 2 + (-192 : ℤ) * x 3 + (-88 : ℤ) * x 7 + (75 : ℤ) * x 20 + (176 : ℤ) * x 21 + (192 : ℤ) * x 25 + (507 : ℤ) * x 26 + (891 : ℤ) * x 27 + (1275 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0289 x h
  have r4 := rank_120 x h
  have r5 := rank5_0563 x h
  have r6 := rank_180 x h
  have r7 := rank5_1055 x h
  linear_combination 5 * r0 + 43 * r1 + 15 * r2 + 17 * r3 + 44 * r4 + 25 * r5 + 26 * r6 + 17 * r7

theorem cut5_0921 (x : Coord) (h : Valid x) : (1765588 : ℤ) ≤ (-1300 : ℤ) * x 0 + (-960 : ℤ) * x 1 + (-576 : ℤ) * x 2 + (-192 : ℤ) * x 3 + (-88 : ℤ) * x 7 + (50 : ℤ) * x 20 + (176 : ℤ) * x 21 + (192 : ℤ) * x 25 + (532 : ℤ) * x 26 + (891 : ℤ) * x 27 + (1275 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_101 x h
  have r2 := rank_113 x h
  have r3 := rank5_0289 x h
  have r4 := rank_120 x h
  have r5 := rank5_0593 x h
  have r6 := rank_180 x h
  have r7 := rank5_1055 x h
  linear_combination 5 * r0 + 43 * r1 + 15 * r2 + 17 * r3 + 44 * r4 + 25 * r5 + 26 * r6 + 17 * r7

theorem cut5_0922 (x : Coord) (h : Valid x) : (2510278 : ℤ) ≤ (-1833 : ℤ) * x 0 + (-1289 : ℤ) * x 1 + (-816 : ℤ) * x 2 + (-309 : ℤ) * x 3 + (-139 : ℤ) * x 7 + (79 : ℤ) * x 21 + (136 : ℤ) * x 24 + (272 : ℤ) * x 25 + (816 : ℤ) * x 26 + (1287 : ℤ) * x 27 + (1796 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank5_0208 x h
  have r3 := rank5_0327 x h
  have r4 := rank_124 x h
  have r5 := rank5_0600 x h
  have r6 := rank5_0622 x h
  have r7 := rank5_0892 x h
  have r8 := rank5_0893 x h
  have r9 := rank5_1055 x h
  linear_combination 5 * r0 + 48 * r1 + 12 * r2 + 39 * r3 + 71 * r4 + 2 * r5 + 35 * r6 + 11 * r7 + 37 * r8 + 12 * r9

theorem cut5_0923 (x : Coord) (h : Valid x) : (2512109 : ℤ) ≤ (-1833 : ℤ) * x 0 + (-1289 : ℤ) * x 1 + (-816 : ℤ) * x 2 + (-272 : ℤ) * x 3 + (-97 : ℤ) * x 4 + (-79 : ℤ) * x 7 + (139 : ℤ) * x 21 + (309 : ℤ) * x 25 + (816 : ℤ) * x 26 + (1289 : ℤ) * x 27 + (1833 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_100 x h
  have r2 := rank5_0199 x h
  have r3 := rank_113 x h
  have r4 := rank_124 x h
  have r5 := rank_144 x h
  have r6 := rank5_0876 x h
  have r7 := rank_194 x h
  have r8 := rank5_1055 x h
  linear_combination 5 * r0 + 48 * r1 + 12 * r2 + 39 * r3 + 71 * r4 + 37 * r5 + 11 * r6 + 37 * r7 + 12 * r8

theorem cut5_0924 (x : Coord) (h : Valid x) : (386882 : ℤ) ≤ (-284 : ℤ) * x 0 + (-198 : ℤ) * x 1 + (-117 : ℤ) * x 2 + (-43 : ℤ) * x 3 + (-21 : ℤ) * x 7 + (-40 : ℤ) * x 16 + (34 : ℤ) * x 21 + (48 : ℤ) * x 25 + (129 : ℤ) * x 26 + (203 : ℤ) * x 27 + (289 : ℤ) * x 28 := by
  have r0 := rank5_0164 x h
  have r1 := rank5_0185 x h
  have r2 := rank5_0196 x h
  have r3 := rank5_0229 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0434 x h
  have r6 := rank5_0642 x h
  have r7 := rank5_0791 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 1 * r2 + 2 * r3 + 13 * r4 + 1 * r5 + 5 * r6 + 11 * r7 + 3 * r8

theorem cut5_0925 (x : Coord) (h : Valid x) : (387225 : ℤ) ≤ (-284 : ℤ) * x 0 + (-198 : ℤ) * x 1 + (-117 : ℤ) * x 2 + (-43 : ℤ) * x 3 + (-22 : ℤ) * x 7 + (-39 : ℤ) * x 16 + (33 : ℤ) * x 21 + (48 : ℤ) * x 25 + (129 : ℤ) * x 26 + (204 : ℤ) * x 27 + (289 : ℤ) * x 28 := by
  have r0 := rank5_0164 x h
  have r1 := rank5_0185 x h
  have r2 := rank5_0197 x h
  have r3 := rank5_0229 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0458 x h
  have r6 := rank5_0642 x h
  have r7 := rank5_0791 x h
  have r8 := rank_191 x h
  linear_combination 5 * r0 + 2 * r1 + 1 * r2 + 2 * r3 + 13 * r4 + 1 * r5 + 5 * r6 + 11 * r7 + 3 * r8

theorem cut5_0926 (x : Coord) (h : Valid x) : (1898767 : ℤ) ≤ (-1392 : ℤ) * x 0 + (-964 : ℤ) * x 1 + (-609 : ℤ) * x 2 + (-190 : ℤ) * x 3 + (-120 : ℤ) * x 7 + (-180 : ℤ) * x 19 + (127 : ℤ) * x 21 + (202 : ℤ) * x 25 + (618 : ℤ) * x 26 + (1040 : ℤ) * x 27 + (1468 : ℤ) * x 28 := by
  have r0 := rank5_0005 x h
  have r1 := rank5_0046 x h
  have r2 := rank5_0136 x h
  have r3 := rank5_0156 x h
  have r4 := rank_097 x h
  have r5 := rank_100 x h
  have r6 := rank5_0198 x h
  have r7 := rank_113 x h
  have r8 := rank5_0863 x h
  have r9 := rank_171 x h
  have r10 := rank_180 x h
  have r11 := rank5_1051 x h
  linear_combination 6 * r0 + 3 * r1 + 9 * r2 + 3 * r3 + 31 * r4 + 4 * r5 + 1 * r6 + 70 * r7 + 9 * r8 + 73 * r9 + 4 * r10 + 1 * r11

theorem cut5_0927 (x : Coord) (h : Valid x) : (10989061 : ℤ) ≤ (-8766 : ℤ) * x 0 + (-5930 : ℤ) * x 1 + (-3094 : ℤ) * x 2 + (-669 : ℤ) * x 3 + (-717 : ℤ) * x 7 + (597 : ℤ) * x 21 + (-856 : ℤ) * x 24 + (1020 : ℤ) * x 25 + (3505 : ℤ) * x 26 + (6037 : ℤ) * x 27 + (8873 : ℤ) * x 28 := by
  have r0 := rank5_0014 x h
  have r1 := rank5_0015 x h
  have r2 := rank5_0109 x h
  have r3 := rank5_0115 x h
  have r4 := rank5_0119 x h
  have r5 := rank_097 x h
  have r6 := rank_100 x h
  have r7 := rank5_0231 x h
  have r8 := rank_113 x h
  have r9 := rank_123 x h
  have r10 := rank_144 x h
  have r11 := rank_194 x h
  have r12 := rank5_1055 x h
  linear_combination 6 * r0 + 101 * r1 + 54 * r2 + 47 * r3 + 6 * r4 + 63 * r5 + 232 * r6 + 6 * r7 + 177 * r8 + 304 * r9 + 178 * r10 + 238 * r11 + 6 * r12

theorem cut5_0928 (x : Coord) (h : Valid x) : (3815447 : ℤ) ≤ (-2879 : ℤ) * x 0 + (-2003 : ℤ) * x 1 + (-1158 : ℤ) * x 2 + (-366 : ℤ) * x 3 + (-62 : ℤ) * x 7 + (-400 : ℤ) * x 14 + (320 : ℤ) * x 21 + (500 : ℤ) * x 25 + (1176 : ℤ) * x 26 + (2002 : ℤ) * x 27 + (2870 : ℤ) * x 28 := by
  have r0 := rank5_0036 x h
  have r1 := rank5_0043 x h
  have r2 := rank5_0044 x h
  have r3 := rank5_0149 x h
  have r4 := rank5_0169 x h
  have r5 := rank_100 x h
  have r6 := rank5_0262 x h
  have r7 := rank_112 x h
  have r8 := rank5_0296 x h
  have r9 := rank5_0401 x h
  have r10 := rank5_0448 x h
  have r11 := rank5_0599 x h
  have r12 := rank5_0620 x h
  have r13 := rank_161 x h
  have r14 := rank5_0945 x h
  have r15 := rank5_1055 x h
  linear_combination 6 * r0 + 4 * r1 + 14 * r2 + 14 * r3 + 54 * r4 + 14 * r5 + 31 * r6 + 31 * r7 + 6 * r8 + 66 * r9 + 40 * r10 + 10 * r11 + 8 * r12 + 72 * r13 + 62 * r14 + 6 * r15

theorem cut5_0929 (x : Coord) (h : Valid x) : (1288357 : ℤ) ≤ (-1013 : ℤ) * x 0 + (-715 : ℤ) * x 1 + (-417 : ℤ) * x 2 + (-149 : ℤ) * x 3 + (30 : ℤ) * x 4 + (27 : ℤ) * x 7 + (106 : ℤ) * x 21 + (132 : ℤ) * x 25 + (374 : ℤ) * x 26 + (672 : ℤ) * x 27 + (953 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank5_0050 x h
  have r2 := rank_097 x h
  have r3 := rank_102 x h
  have r4 := rank5_0246 x h
  have r5 := rank_113 x h
  have r6 := rank_121 x h
  have r7 := rank_146 x h
  have r8 := rank_176 x h
  have r9 := rank_181 x h
  have r10 := rank5_0949 x h
  linear_combination 6 * r0 + 4 * r1 + 11 * r2 + 17 * r3 + 17 * r4 + 4 * r5 + 43 * r6 + 17 * r7 + 13 * r8 + 4 * r9 + 13 * r10

theorem cut5_0930 (x : Coord) (h : Valid x) : (451467 : ℤ) ≤ (-349 : ℤ) * x 0 + (-241 : ℤ) * x 1 + (-140 : ℤ) * x 2 + (-36 : ℤ) * x 3 + (-24 : ℤ) * x 7 + (36 : ℤ) * x 21 + (-22 : ℤ) * x 24 + (44 : ℤ) * x 25 + (140 : ℤ) * x 26 + (242 : ℤ) * x 27 + (350 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_100 x h
  have r2 := rank5_0195 x h
  have r3 := rank_113 x h
  have r4 := rank5_0285 x h
  have r5 := rank5_0364 x h
  have r6 := rank_124 x h
  have r7 := rank5_0651 x h
  have r8 := rank_144 x h
  have r9 := rank_194 x h
  have r10 := rank5_1055 x h
  linear_combination 6 * r0 + 8 * r1 + 2 * r2 + 8 * r3 + 2 * r4 + 4 * r5 + 6 * r6 + 1 * r7 + 7 * r8 + 8 * r9 + 2 * r10

theorem cut5_0931 (x : Coord) (h : Valid x) : (1166276 : ℤ) ≤ (-899 : ℤ) * x 0 + (-637 : ℤ) * x 1 + (-375 : ℤ) * x 2 + (-137 : ℤ) * x 3 + (-36 : ℤ) * x 7 + (104 : ℤ) * x 14 + (54 : ℤ) * x 21 + (116 : ℤ) * x 25 + (375 : ℤ) * x 26 + (601 : ℤ) * x 27 + (834 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_101 x h
  have r2 := rank_102 x h
  have r3 := rank5_0234 x h
  have r4 := rank5_0242 x h
  have r5 := rank5_0446 x h
  have r6 := rank5_0597 x h
  have r7 := rank_150 x h
  have r8 := rank5_0878 x h
  have r9 := rank5_0954 x h
  linear_combination 6 * r0 + 10 * r1 + 11 * r2 + 3 * r3 + 29 * r4 + 22 * r5 + 11 * r6 + 15 * r7 + 21 * r8 + 3 * r9

theorem cut5_0932 (x : Coord) (h : Valid x) : (1195182 : ℤ) ≤ (-884 : ℤ) * x 0 + (-657 : ℤ) * x 1 + (-385 : ℤ) * x 2 + (-118 : ℤ) * x 3 + (-23 : ℤ) * x 7 + (-39 : ℤ) * x 9 + (129 : ℤ) * x 21 + (136 : ℤ) * x 25 + (345 : ℤ) * x 26 + (612 : ℤ) * x 27 + (884 : ℤ) * x 28 := by
  have r0 := rank5_0043 x h
  have r1 := rank_097 x h
  have r2 := rank_100 x h
  have r3 := rank_101 x h
  have r4 := rank5_0285 x h
  have r5 := rank_120 x h
  have r6 := rank5_0713 x h
  have r7 := rank5_0722 x h
  have r8 := rank5_0786 x h
  have r9 := rank_180 x h
  have r10 := rank5_1051 x h
  linear_combination 6 * r0 + 11 * r1 + 5 * r2 + 15 * r3 + 11 * r4 + 45 * r5 + 12 * r6 + 6 * r7 + 5 * r8 + 15 * r9 + 5 * r10

theorem cut5_0933 (x : Coord) (h : Valid x) : (654342 : ℤ) ≤ (-477 : ℤ) * x 0 + (-333 : ℤ) * x 1 + (-205 : ℤ) * x 2 + (-72 : ℤ) * x 3 + (-32 : ℤ) * x 5 + (-39 : ℤ) * x 7 + (76 : ℤ) * x 21 + (73 : ℤ) * x 25 + (199 : ℤ) * x 26 + (333 : ℤ) * x 27 + (477 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank5_0098 x h
  have r2 := rank_101 x h
  have r3 := rank5_0285 x h
  have r4 := rank5_0341 x h
  have r5 := rank_119 x h
  have r6 := rank5_0737 x h
  have r7 := rank5_0750 x h
  have r8 := rank5_0777 x h
  have r9 := rank_180 x h
  have r10 := rank5_1048 x h
  have r11 := rank5_1055 x h
  linear_combination 6 * r0 + 2 * r1 + 8 * r2 + 20 * r3 + 1 * r4 + 6 * r5 + 1 * r6 + 9 * r7 + 10 * r8 + 7 * r9 + 1 * r10 + 1 * r11

theorem cut5_0934 (x : Coord) (h : Valid x) : (609135 : ℤ) ≤ (-467 : ℤ) * x 0 + (-327 : ℤ) * x 1 + (-192 : ℤ) * x 2 + (-56 : ℤ) * x 3 + (28 : ℤ) * x 7 + (-64 : ℤ) * x 14 + (6 : ℤ) * x 21 + (80 : ℤ) * x 25 + (192 : ℤ) * x 26 + (332 : ℤ) * x 27 + (468 : ℤ) * x 28 := by
  have r0 := rank5_0044 x h
  have r1 := rank5_0149 x h
  have r2 := rank5_0169 x h
  have r3 := rank_100 x h
  have r4 := rank5_0262 x h
  have r5 := rank_112 x h
  have r6 := rank5_0275 x h
  have r7 := rank5_0457 x h
  have r8 := rank5_0497 x h
  have r9 := rank5_0535 x h
  have r10 := rank_161 x h
  have r11 := rank5_0718 x h
  have r12 := rank5_0945 x h
  have r13 := rank5_0989 x h
  linear_combination 6 * r0 + 6 * r1 + 4 * r2 + 2 * r3 + 5 * r4 + 3 * r5 + 2 * r6 + 4 * r7 + 10 * r8 + 4 * r9 + 10 * r10 + 4 * r11 + 6 * r12 + 4 * r13

theorem cut5_0935 (x : Coord) (h : Valid x) : (2443328 : ℤ) ≤ (-1937 : ℤ) * x 0 + (-1359 : ℤ) * x 1 + (-781 : ℤ) * x 2 + (-260 : ℤ) * x 3 + (98 : ℤ) * x 7 + (243 : ℤ) * x 21 + (-86 : ℤ) * x 24 + (260 : ℤ) * x 25 + (696 : ℤ) * x 26 + (1274 : ℤ) * x 27 + (1852 : ℤ) * x 28 := by
  have r0 := rank5_0047 x h
  have r1 := rank_095 x h
  have r2 := rank_097 x h
  have r3 := rank_100 x h
  have r4 := rank_113 x h
  have r5 := rank5_0285 x h
  have r6 := rank_121 x h
  have r7 := rank_144 x h
  have r8 := rank5_0921 x h
  linear_combination 6 * r0 + 17 * r1 + 8 * r2 + 57 * r3 + 24 * r4 + 6 * r5 + 85 * r6 + 29 * r7 + 57 * r8

theorem cut5_0936 (x : Coord) (h : Valid x) : (4268307 : ℤ) ≤ (-3203 : ℤ) * x 0 + (-2235 : ℤ) * x 1 + (-1292 : ℤ) * x 2 + (-403 : ℤ) * x 3 + (-259 : ℤ) * x 7 + (-444 : ℤ) * x 18 + (537 : ℤ) * x 21 + (461 : ℤ) * x 25 + (1350 : ℤ) * x 26 + (2260 : ℤ) * x 27 + (3228 : ℤ) * x 28 := by
  have r0 := rank5_0047 x h
  have r1 := rank5_0048 x h
  have r2 := rank5_0189 x h
  have r3 := rank5_0255 x h
  have r4 := rank5_0266 x h
  have r5 := rank_113 x h
  have r6 := rank5_0285 x h
  have r7 := rank5_0288 x h
  have r8 := rank5_0386 x h
  have r9 := rank5_0658 x h
  have r10 := rank_146 x h
  have r11 := rank5_0677 x h
  have r12 := rank5_1007 x h
  have r13 := rank5_1013 x h
  have r14 := rank5_1054 x h
  have r15 := rank5_1055 x h
  linear_combination 6 * r0 + 21 * r1 + 86 * r2 + 23 * r3 + 2 * r4 + 37 * r5 + 27 * r6 + 36 * r7 + 79 * r8 + 36 * r9 + 14 * r10 + 23 * r11 + 50 * r12 + 8 * r13 + 21 * r14 + 15 * r15

theorem cut5_0937 (x : Coord) (h : Valid x) : (551271 : ℤ) ≤ (-407 : ℤ) * x 0 + (-283 : ℤ) * x 1 + (-172 : ℤ) * x 2 + (-62 : ℤ) * x 3 + (-58 : ℤ) * x 7 + (42 : ℤ) * x 16 + (2 : ℤ) * x 21 + (62 : ℤ) * x 25 + (182 : ℤ) * x 26 + (292 : ℤ) * x 27 + (402 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_098 x h
  have r3 := rank_115 x h
  have r4 := rank5_0454 x h
  have r5 := rank5_0739 x h
  have r6 := rank5_0774 x h
  have r7 := rank5_0775 x h
  have r8 := rank5_0816 x h
  have r9 := rank5_0843 x h
  linear_combination 6 * r0 + 2 * r1 + 6 * r2 + 14 * r3 + 10 * r4 + 4 * r5 + 13 * r6 + 1 * r7 + 4 * r8 + 2 * r9

theorem cut5_0938 (x : Coord) (h : Valid x) : (806224 : ℤ) ≤ (-634 : ℤ) * x 0 + (-452 : ℤ) * x 1 + (-270 : ℤ) * x 2 + (-97 : ℤ) * x 3 + (53 : ℤ) * x 7 + (44 : ℤ) * x 16 + (11 : ℤ) * x 21 + (89 : ℤ) * x 25 + (270 : ℤ) * x 26 + (402 : ℤ) * x 27 + (584 : ℤ) * x 28 := by
  have r0 := rank5_0057 x h
  have r1 := rank5_0143 x h
  have r2 := rank_113 x h
  have r3 := rank_127 x h
  have r4 := rank_142 x h
  have r5 := rank_149 x h
  have r6 := rank5_0707 x h
  have r7 := rank5_0767 x h
  have r8 := rank5_0841 x h
  linear_combination 6 * r0 + 16 * r1 + 4 * r2 + 35 * r3 + 6 * r4 + 2 * r5 + 1 * r6 + 15 * r7 + 6 * r8

theorem cut5_0939 (x : Coord) (h : Valid x) : (2250409 : ℤ) ≤ (-1653 : ℤ) * x 0 + (-1145 : ℤ) * x 1 + (-720 : ℤ) * x 2 + (-260 : ℤ) * x 3 + (-158 : ℤ) * x 7 + (97 : ℤ) * x 15 + (-111 : ℤ) * x 21 + (266 : ℤ) * x 25 + (720 : ℤ) * x 26 + (1228 : ℤ) * x 27 + (1736 : ℤ) * x 28 := by
  have r0 := rank5_0060 x h
  have r1 := rank5_0102 x h
  have r2 := rank5_0145 x h
  have r3 := rank5_0146 x h
  have r4 := rank_098 x h
  have r5 := rank_113 x h
  have r6 := rank_133 x h
  have r7 := rank_144 x h
  have r8 := rank5_0880 x h
  have r9 := rank5_0926 x h
  have r10 := rank5_0957 x h
  have r11 := rank5_0960 x h
  linear_combination 6 * r0 + 6 * r1 + 22 * r2 + 9 * r3 + 28 * r4 + 21 * r5 + 83 * r6 + 25 * r7 + 6 * r8 + 6 * r9 + 25 * r10 + 17 * r11


end LeapsInBounds.Proofs.Golomb586Case5Direct
