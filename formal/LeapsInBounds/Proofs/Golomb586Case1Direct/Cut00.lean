/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank18
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank11
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank07
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank06
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank00
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank04
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank08
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank05
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem cut_000 (x : Coord) (h : Valid x) : (57629882542 : ℤ) ≤ (-42971262 : ℤ) * x 0 + (-29872212 : ℤ) * x 1 + (-19009584 : ℤ) * x 2 + (-5910538 : ℤ) * x 3 + (-3035144 : ℤ) * x 7 + (1597444 : ℤ) * x 11 + (-1597444 : ℤ) * x 17 + (638978 : ℤ) * x 19 + (798722 : ℤ) * x 21 + (5910540 : ℤ) * x 25 + (19009584 : ℤ) * x 26 + (32108634 : ℤ) * x 27 + (42332282 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_167 x h
  have r2 := rank_148 x h
  have r3 := rank_128 x h
  have r4 := rank_113 x h
  have r5 := rank_101 x h
  have r6 := rank_092 x h
  have r7 := rank_056 x h
  have r8 := rank_051 x h
  have r9 := rank_004 x h
  linear_combination 798722 * r0 + 638978 * r1 + 638978 * r2 + 2236422 * r3 + 479233 * r4 + 1597444 * r5 + 159744 * r6 + 1 * r7 + 1 * r8 + 2 * r9

theorem cut_001 (x : Coord) (h : Valid x) : (57562909991 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-3025479 : ℤ) * x 7 + (1592357 : ℤ) * x 11 + (-1114650 : ℤ) * x 18 + (318472 : ℤ) * x 19 + (-796178 : ℤ) * x 21 + (7006362 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (32006379 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_167 x h
  have r2 := rank_148 x h
  have r3 := rank_128 x h
  have r4 := rank_113 x h
  have r5 := rank_098 x h
  have r6 := rank_092 x h
  have r7 := rank_039 x h
  have r8 := rank_012 x h
  have r9 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1592357 * r5 + 159236 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_002 (x : Coord) (h : Valid x) : (57852718991 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-3025479 : ℤ) * x 7 + (1592357 : ℤ) * x 11 + (-1114650 : ℤ) * x 18 + (318472 : ℤ) * x 19 + (-3025478 : ℤ) * x 21 + (7006362 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (32006379 : ℤ) * x 27 + (44745241 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_167 x h
  have r2 := rank_148 x h
  have r3 := rank_133 x h
  have r4 := rank_113 x h
  have r5 := rank_098 x h
  have r6 := rank_092 x h
  have r7 := rank_039 x h
  have r8 := rank_012 x h
  have r9 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1592357 * r5 + 159236 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_003 (x : Coord) (h : Valid x) : (57618642416 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-3025479 : ℤ) * x 7 + (1592357 : ℤ) * x 11 + (-1114650 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-796178 : ℤ) * x 21 + (7006362 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (32006379 : ℤ) * x 27 + (42834412 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_173 x h
  have r2 := rank_148 x h
  have r3 := rank_128 x h
  have r4 := rank_113 x h
  have r5 := rank_098 x h
  have r6 := rank_092 x h
  have r7 := rank_039 x h
  have r8 := rank_012 x h
  have r9 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1592357 * r5 + 159236 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_004 (x : Coord) (h : Valid x) : (57908451416 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-3025479 : ℤ) * x 7 + (1592357 : ℤ) * x 11 + (-1114650 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3025478 : ℤ) * x 21 + (7006362 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (32006379 : ℤ) * x 27 + (45063712 : ℤ) * x 28 := by
  have r0 := rank_185 x h
  have r1 := rank_173 x h
  have r2 := rank_148 x h
  have r3 := rank_133 x h
  have r4 := rank_113 x h
  have r5 := rank_098 x h
  have r6 := rank_092 x h
  have r7 := rank_039 x h
  have r8 := rank_012 x h
  have r9 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1592357 * r5 + 159236 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_005 (x : Coord) (h : Valid x) : (56998100999 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-16719745 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-3662422 : ℤ) * x 7 + (-1114650 : ℤ) * x 11 + (636943 : ℤ) * x 19 + (1433122 : ℤ) * x 21 + (7006362 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (29458608 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_148 x h
  have r3 := rank_123 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_039 x h
  have r8 := rank_012 x h
  have r9 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1592357 * r5 + 159236 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_006 (x : Coord) (h : Valid x) : (57283451399 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1433122 : ℤ) * x 7 + (-1114650 : ℤ) * x 11 + (636943 : ℤ) * x 19 + (1433122 : ℤ) * x 21 + (7006362 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (29458608 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_148 x h
  have r3 := rank_124 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_039 x h
  have r8 := rank_012 x h
  have r9 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1592357 * r5 + 159236 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_007 (x : Coord) (h : Valid x) : (57571031099 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1433122 : ℤ) * x 7 + (-1114650 : ℤ) * x 11 + (636943 : ℤ) * x 19 + (-796178 : ℤ) * x 21 + (7006362 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (31687908 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_148 x h
  have r3 := rank_128 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_039 x h
  have r8 := rank_012 x h
  have r9 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1592357 * r5 + 159236 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_008 (x : Coord) (h : Valid x) : (57376524770 : ℤ) ≤ (-43550974 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1831211 : ℤ) * x 7 + (2945861 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (17436306 : ℤ) * x 26 + (29458608 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_157 x h
  have r3 := rank_125 x h
  have r4 := rank_119 x h
  have r5 := rank_119 x h
  have r6 := rank_113 x h
  have r7 := rank_098 x h
  have r8 := rank_097 x h
  have r9 := rank_092 x h
  have r10 := rank_039 x h
  have r11 := rank_012 x h
  have r12 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 716561 * r3 + 1114650 * r4 + 398089 * r5 + 477707 * r6 + 1114650 * r7 + 477707 * r8 + 159236 * r9 + 1 * r10 + 1 * r11 + 1 * r12

theorem cut_009 (x : Coord) (h : Valid x) : (57570155362 : ℤ) ≤ (-43550974 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1831211 : ℤ) * x 7 + (1433122 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (29458608 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_157 x h
  have r3 := rank_125 x h
  have r4 := rank_124 x h
  have r5 := rank_124 x h
  have r6 := rank_113 x h
  have r7 := rank_098 x h
  have r8 := rank_097 x h
  have r9 := rank_092 x h
  have r10 := rank_039 x h
  have r11 := rank_012 x h
  have r12 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 716561 * r3 + 1114650 * r4 + 398089 * r5 + 477707 * r6 + 1114650 * r7 + 477707 * r8 + 159236 * r9 + 1 * r10 + 1 * r11 + 1 * r12

theorem cut_010 (x : Coord) (h : Valid x) : (57663308292 : ℤ) ≤ (-43550974 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1831211 : ℤ) * x 7 + (716561 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (30175169 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_157 x h
  have r3 := rank_129 x h
  have r4 := rank_124 x h
  have r5 := rank_124 x h
  have r6 := rank_113 x h
  have r7 := rank_098 x h
  have r8 := rank_097 x h
  have r9 := rank_092 x h
  have r10 := rank_039 x h
  have r11 := rank_012 x h
  have r12 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 716561 * r3 + 1114650 * r4 + 398089 * r5 + 477707 * r6 + 1114650 * r7 + 477707 * r8 + 159236 * r9 + 1 * r10 + 1 * r11 + 1 * r12

theorem cut_011 (x : Coord) (h : Valid x) : (57952321114 : ℤ) ≤ (-43550974 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1831211 : ℤ) * x 7 + (-1512739 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (31687908 : ℤ) * x 27 + (43232502 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_157 x h
  have r3 := rank_134 x h
  have r4 := rank_128 x h
  have r5 := rank_128 x h
  have r6 := rank_113 x h
  have r7 := rank_098 x h
  have r8 := rank_097 x h
  have r9 := rank_092 x h
  have r10 := rank_039 x h
  have r11 := rank_012 x h
  have r12 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 716561 * r3 + 1114650 * r4 + 398089 * r5 + 477707 * r6 + 1114650 * r7 + 477707 * r8 + 159236 * r9 + 1 * r10 + 1 * r11 + 1 * r12

theorem cut_012 (x : Coord) (h : Valid x) : (57098737993 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-16719745 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-3662422 : ℤ) * x 7 + (-1114650 : ℤ) * x 11 + (1433122 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (29458608 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_157 x h
  have r3 := rank_123 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_097 x h
  have r7 := rank_092 x h
  have r8 := rank_039 x h
  have r9 := rank_012 x h
  have r10 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1114650 * r5 + 477707 * r6 + 159236 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_013 (x : Coord) (h : Valid x) : (57384088393 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1433122 : ℤ) * x 7 + (-1114650 : ℤ) * x 11 + (1433122 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (29458608 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_157 x h
  have r3 := rank_124 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_097 x h
  have r7 := rank_092 x h
  have r8 := rank_039 x h
  have r9 := rank_012 x h
  have r10 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1114650 * r5 + 477707 * r6 + 159236 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_014 (x : Coord) (h : Valid x) : (57671668093 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1433122 : ℤ) * x 7 + (-1114650 : ℤ) * x 11 + (-796178 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (31687908 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_157 x h
  have r3 := rank_128 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_097 x h
  have r7 := rank_092 x h
  have r8 := rank_039 x h
  have r9 := rank_012 x h
  have r10 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1114650 * r5 + 477707 * r6 + 159236 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_015 (x : Coord) (h : Valid x) : (57961477093 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1433122 : ℤ) * x 7 + (-1114650 : ℤ) * x 11 + (-3025478 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (31687908 : ℤ) * x 27 + (44745241 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_165 x h
  have r2 := rank_157 x h
  have r3 := rank_133 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_097 x h
  have r7 := rank_092 x h
  have r8 := rank_039 x h
  have r9 := rank_012 x h
  have r10 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1114650 * r5 + 477707 * r6 + 159236 * r7 + 1 * r8 + 1 * r9 + 1 * r10

theorem cut_016 (x : Coord) (h : Valid x) : (57154151947 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-16719745 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-3662422 : ℤ) * x 7 + (-1114650 : ℤ) * x 11 + (-318471 : ℤ) * x 19 + (1433122 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (29777079 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_167 x h
  have r2 := rank_157 x h
  have r3 := rank_123 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_039 x h
  have r8 := rank_012 x h
  have r9 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1592357 * r5 + 159236 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_017 (x : Coord) (h : Valid x) : (57439502347 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1433122 : ℤ) * x 7 + (-1114650 : ℤ) * x 11 + (-318471 : ℤ) * x 19 + (1433122 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (29777079 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_167 x h
  have r2 := rank_157 x h
  have r3 := rank_124 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_039 x h
  have r8 := rank_012 x h
  have r9 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1592357 * r5 + 159236 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_018 (x : Coord) (h : Valid x) : (57727082047 : ℤ) ≤ (-42834413 : ℤ) * x 0 + (-29777079 : ℤ) * x 1 + (-18949045 : ℤ) * x 2 + (-5891712 : ℤ) * x 3 + (-1433122 : ℤ) * x 7 + (-1114650 : ℤ) * x 11 + (-318471 : ℤ) * x 19 + (-796178 : ℤ) * x 21 + (7643305 : ℤ) * x 25 + (18949045 : ℤ) * x 26 + (32006379 : ℤ) * x 27 + (42515941 : ℤ) * x 28 := by
  have r0 := rank_189 x h
  have r1 := rank_167 x h
  have r2 := rank_157 x h
  have r3 := rank_128 x h
  have r4 := rank_113 x h
  have r5 := rank_097 x h
  have r6 := rank_092 x h
  have r7 := rank_039 x h
  have r8 := rank_012 x h
  have r9 := rank_002 x h
  linear_combination 1114650 * r0 + 318471 * r1 + 636943 * r2 + 2229300 * r3 + 477707 * r4 + 1592357 * r5 + 159236 * r6 + 1 * r7 + 1 * r8 + 1 * r9

theorem cut_019 (x : Coord) (h : Valid x) : (56747916787 : ℤ) ≤ (-41666724 : ℤ) * x 0 + (-29166682 : ℤ) * x 1 + (-18749973 : ℤ) * x 2 + (-6249954 : ℤ) * x 3 + (-2777778 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1388888 : ℤ) * x 11 + (-1388889 : ℤ) * x 17 + (694445 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-1388890 : ℤ) * x 21 + (-694442 : ℤ) * x 22 + (6249955 : ℤ) * x 25 + (18749973 : ℤ) * x 26 + (31250015 : ℤ) * x 27 + (43750056 : ℤ) * x 28 := by
  have r0 := rank_173 x h
  have r1 := rank_142 x h
  have r2 := rank_133 x h
  have r3 := rank_113 x h
  have r4 := rank_102 x h
  have r5 := rank_101 x h
  have r6 := rank_069 x h
  have r7 := rank_059 x h
  have r8 := rank_044 x h
  have r9 := rank_004 x h
  linear_combination 1388889 * r0 + 694444 * r1 + 2083333 * r2 + 694444 * r3 + 694444 * r4 + 694444 * r5 + 19 * r6 + 2 * r7 + 1 * r8 + 1 * r9

end LeapsInBounds.Proofs.Golomb586Case1Direct
