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

def ps5_0072List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5),
   (4, 5), (5, 6), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12),
   (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18),
   (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0072 : Finset (Fin 29 × Fin 29) := ps5_0072List.toFinset

theorem tel_rank5_0072 (x : Coord) : sumDist x ps5_0072 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (-1 : ℤ) * x 2 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (2 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0072]
  rw [List.sum_toFinset _ (by decide : ps5_0072List.Nodup)]
  norm_num [ps5_0072List]
  <;> ring

theorem rank5_0072 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (-1 : ℤ) * x 2 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (2 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0072 (by decide)
  have hc : ps5_0072.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0072 x] at hb
  exact hb

def ps5_0073List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5),
   (5, 6), (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12),
   (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18),
   (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0073 : Finset (Fin 29 × Fin 29) := ps5_0073List.toFinset

theorem tel_rank5_0073 (x : Coord) : sumDist x ps5_0073 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0073]
  rw [List.sum_toFinset _ (by decide : ps5_0073List.Nodup)]
  norm_num [ps5_0073List]
  <;> ring

theorem rank5_0073 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0073 (by decide)
  have hc : ps5_0073.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0073 x] at hb
  exact hb

def ps5_0074List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5),
   (5, 6), (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12),
   (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18),
   (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0074 : Finset (Fin 29 × Fin 29) := ps5_0074List.toFinset

theorem tel_rank5_0074 (x : Coord) : sumDist x ps5_0074 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0074]
  rw [List.sum_toFinset _ (by decide : ps5_0074List.Nodup)]
  norm_num [ps5_0074List]
  <;> ring

theorem rank5_0074 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0074 (by decide)
  have hc : ps5_0074.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0074 x] at hb
  exact hb

def ps5_0075List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5),
   (4, 5), (5, 6), (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11),
   (10, 12), (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17),
   (16, 18), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23),
   (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0075 : Finset (Fin 29 × Fin 29) := ps5_0075List.toFinset

theorem tel_rank5_0075 (x : Coord) : sumDist x ps5_0075 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (-1 : ℤ) * x 2 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (2 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0075]
  rw [List.sum_toFinset _ (by decide : ps5_0075List.Nodup)]
  norm_num [ps5_0075List]
  <;> ring

theorem rank5_0075 (x : Coord) (h : Valid x) : (1770 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (-1 : ℤ) * x 2 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (2 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0075 (by decide)
  have hc : ps5_0075.card = 59 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0075 x] at hb
  exact hb

def ps5_0076List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11), (10, 12),
   (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18),
   (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0076 : Finset (Fin 29 × Fin 29) := ps5_0076List.toFinset

theorem tel_rank5_0076 (x : Coord) : sumDist x ps5_0076 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 11 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0076]
  rw [List.sum_toFinset _ (by decide : ps5_0076List.Nodup)]
  norm_num [ps5_0076List]
  <;> ring

theorem rank5_0076 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 11 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0076 (by decide)
  have hc : ps5_0076.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0076 x] at hb
  exact hb

def ps5_0077List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11),
   (10, 12), (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17),
   (16, 18), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23),
   (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0077 : Finset (Fin 29 × Fin 29) := ps5_0077List.toFinset

theorem tel_rank5_0077 (x : Coord) : sumDist x ps5_0077 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0077]
  rw [List.sum_toFinset _ (by decide : ps5_0077List.Nodup)]
  norm_num [ps5_0077List]
  <;> ring

theorem rank5_0077 (x : Coord) (h : Valid x) : (1770 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0077 (by decide)
  have hc : ps5_0077.card = 59 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0077 x] at hb
  exact hb

def ps5_0078List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (17, 20), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0078 : Finset (Fin 29 × Fin 29) := ps5_0078List.toFinset

theorem tel_rank5_0078 (x : Coord) : sumDist x ps5_0078 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0078]
  rw [List.sum_toFinset _ (by decide : ps5_0078List.Nodup)]
  norm_num [ps5_0078List]
  <;> ring

theorem rank5_0078 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0078 (by decide)
  have hc : ps5_0078.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0078 x] at hb
  exact hb

def ps5_0079List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5),
   (5, 6), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18),
   (17, 19), (17, 20), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0079 : Finset (Fin 29 × Fin 29) := ps5_0079List.toFinset

theorem tel_rank5_0079 (x : Coord) : sumDist x ps5_0079 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0079]
  rw [List.sum_toFinset _ (by decide : ps5_0079List.Nodup)]
  norm_num [ps5_0079List]
  <;> ring

theorem rank5_0079 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0079 (by decide)
  have hc : ps5_0079.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0079 x] at hb
  exact hb


end LeapsInBounds.Proofs.Golomb586Case5Direct
