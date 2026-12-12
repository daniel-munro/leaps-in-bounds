/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Core
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

def ps5_0056List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27),
   (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0056 : Finset (Fin 29 × Fin 29) := ps5_0056List.toFinset

theorem tel_rank5_0056 (x : Coord) : sumDist x ps5_0056 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 17 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0056]
  rw [List.sum_toFinset _ (by decide : ps5_0056List.Nodup)]
  norm_num [ps5_0056List]
  <;> ring

theorem rank5_0056 (x : Coord) (h : Valid x) : (1540 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 17 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0056 (by decide)
  have hc : ps5_0056.card = 55 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0056 x] at hb
  exact hb

def ps5_0057List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27),
   (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0057 : Finset (Fin 29 × Fin 29) := ps5_0057List.toFinset

theorem tel_rank5_0057 (x : Coord) : sumDist x ps5_0057 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0057]
  rw [List.sum_toFinset _ (by decide : ps5_0057List.Nodup)]
  norm_num [ps5_0057List]
  <;> ring

theorem rank5_0057 (x : Coord) (h : Valid x) : (1540 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0057 (by decide)
  have hc : ps5_0057.card = 55 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0057 x] at hb
  exact hb

def ps5_0058List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5),
   (5, 6), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0058 : Finset (Fin 29 × Fin 29) := ps5_0058List.toFinset

theorem tel_rank5_0058 (x : Coord) : sumDist x ps5_0058 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0058]
  rw [List.sum_toFinset _ (by decide : ps5_0058List.Nodup)]
  norm_num [ps5_0058List]
  <;> ring

theorem rank5_0058 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0058 (by decide)
  have hc : ps5_0058.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0058 x] at hb
  exact hb

def ps5_0059List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5),
   (5, 6), (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12),
   (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (17, 18),
   (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0059 : Finset (Fin 29 × Fin 29) := ps5_0059List.toFinset

theorem tel_rank5_0059 (x : Coord) : sumDist x ps5_0059 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0059]
  rw [List.sum_toFinset _ (by decide : ps5_0059List.Nodup)]
  norm_num [ps5_0059List]
  <;> ring

theorem rank5_0059 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0059 (by decide)
  have hc : ps5_0059.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0059 x] at hb
  exact hb

def ps5_0060List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27),
   (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0060 : Finset (Fin 29 × Fin 29) := ps5_0060List.toFinset

theorem tel_rank5_0060 (x : Coord) : sumDist x ps5_0060 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0060]
  rw [List.sum_toFinset _ (by decide : ps5_0060List.Nodup)]
  norm_num [ps5_0060List]
  <;> ring

theorem rank5_0060 (x : Coord) (h : Valid x) : (1540 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0060 (by decide)
  have hc : ps5_0060.card = 55 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0060 x] at hb
  exact hb

def ps5_0061List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0061 : Finset (Fin 29 × Fin 29) := ps5_0061List.toFinset

theorem tel_rank5_0061 (x : Coord) : sumDist x ps5_0061 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0061]
  rw [List.sum_toFinset _ (by decide : ps5_0061List.Nodup)]
  norm_num [ps5_0061List]
  <;> ring

theorem rank5_0061 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0061 (by decide)
  have hc : ps5_0061.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0061 x] at hb
  exact hb

def ps5_0062List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0062 : Finset (Fin 29 × Fin 29) := ps5_0062List.toFinset

theorem tel_rank5_0062 (x : Coord) : sumDist x ps5_0062 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0062]
  rw [List.sum_toFinset _ (by decide : ps5_0062List.Nodup)]
  norm_num [ps5_0062List]
  <;> ring

theorem rank5_0062 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0062 (by decide)
  have hc : ps5_0062.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0062 x] at hb
  exact hb

def ps5_0063List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0063 : Finset (Fin 29 × Fin 29) := ps5_0063List.toFinset

theorem tel_rank5_0063 (x : Coord) : sumDist x ps5_0063 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 14 + (-1 : ℤ) * x 16 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0063]
  rw [List.sum_toFinset _ (by decide : ps5_0063List.Nodup)]
  norm_num [ps5_0063List]
  <;> ring

theorem rank5_0063 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 14 + (-1 : ℤ) * x 16 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0063 (by decide)
  have hc : ps5_0063.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0063 x] at hb
  exact hb


end LeapsInBounds.Proofs.Golomb586Case5Direct
