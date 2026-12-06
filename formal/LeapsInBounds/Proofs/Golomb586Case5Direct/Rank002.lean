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

def ps5_0016List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
   (8, 10), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (18, 20),
   (19, 20), (19, 21), (20, 21), (21, 22), (22, 23), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28),
   (26, 27), (26, 28), (27, 28)]
def ps5_0016 : Finset (Fin 29 × Fin 29) := ps5_0016List.toFinset

theorem tel_rank5_0016 (x : Coord) : sumDist x ps5_0016 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (1 : ℤ) * x 23 + (-4 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0016]
  rw [List.sum_toFinset _ (by decide : ps5_0016List.Nodup)]
  norm_num [ps5_0016List]
  <;> ring

theorem rank5_0016 (x : Coord) (h : Valid x) : (780 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (1 : ℤ) * x 23 + (-4 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0016 (by decide)
  have hc : ps5_0016.card = 39 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0016 x] at hb
  exact hb

def ps5_0017List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
   (8, 9), (8, 10), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (21, 22), (22, 23), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27),
   (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0017 : Finset (Fin 29 × Fin 29) := ps5_0017List.toFinset

theorem tel_rank5_0017 (x : Coord) : sumDist x ps5_0017 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (1 : ℤ) * x 23 + (-4 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0017]
  rw [List.sum_toFinset _ (by decide : ps5_0017List.Nodup)]
  norm_num [ps5_0017List]
  <;> ring

theorem rank5_0017 (x : Coord) (h : Valid x) : (820 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (1 : ℤ) * x 23 + (-4 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0017 (by decide)
  have hc : ps5_0017.card = 40 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0017 x] at hb
  exact hb

def ps5_0018List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16),
   (16, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0018 : Finset (Fin 29 × Fin 29) := ps5_0018List.toFinset

theorem tel_rank5_0018 (x : Coord) : sumDist x ps5_0018 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (1 : ℤ) * x 20 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0018]
  rw [List.sum_toFinset _ (by decide : ps5_0018List.Nodup)]
  norm_num [ps5_0018List]
  <;> ring

theorem rank5_0018 (x : Coord) (h : Valid x) : (990 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (1 : ℤ) * x 20 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0018 (by decide)
  have hc : ps5_0018.card = 44 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0018 x] at hb
  exact hb

def ps5_0019List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16),
   (16, 17), (17, 18), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0019 : Finset (Fin 29 × Fin 29) := ps5_0019List.toFinset

theorem tel_rank5_0019 (x : Coord) : sumDist x ps5_0019 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 8 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0019]
  rw [List.sum_toFinset _ (by decide : ps5_0019List.Nodup)]
  norm_num [ps5_0019List]
  <;> ring

theorem rank5_0019 (x : Coord) (h : Valid x) : (990 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 8 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0019 (by decide)
  have hc : ps5_0019.card = 44 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0019 x] at hb
  exact hb

def ps5_0020List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20),
   (19, 20), (19, 21), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27),
   (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0020 : Finset (Fin 29 × Fin 29) := ps5_0020List.toFinset

theorem tel_rank5_0020 (x : Coord) : sumDist x ps5_0020 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 15 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0020]
  rw [List.sum_toFinset _ (by decide : ps5_0020List.Nodup)]
  norm_num [ps5_0020List]
  <;> ring

theorem rank5_0020 (x : Coord) (h : Valid x) : (1378 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 15 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0020 (by decide)
  have hc : ps5_0020.card = 52 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0020 x] at hb
  exact hb

def ps5_0021List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0021 : Finset (Fin 29 × Fin 29) := ps5_0021List.toFinset

theorem tel_rank5_0021 (x : Coord) : sumDist x ps5_0021 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 17 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0021]
  rw [List.sum_toFinset _ (by decide : ps5_0021List.Nodup)]
  norm_num [ps5_0021List]
  <;> ring

theorem rank5_0021 (x : Coord) (h : Valid x) : (1485 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 17 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0021 (by decide)
  have hc : ps5_0021.card = 54 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0021 x] at hb
  exact hb

def ps5_0022List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 12), (12, 13), (13, 14), (13, 15),
   (14, 15), (14, 16), (15, 16), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22),
   (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps5_0022 : Finset (Fin 29 × Fin 29) := ps5_0022List.toFinset

theorem tel_rank5_0022 (x : Coord) : sumDist x ps5_0022 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 15 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0022]
  rw [List.sum_toFinset _ (by decide : ps5_0022List.Nodup)]
  norm_num [ps5_0022List]
  <;> ring

theorem rank5_0022 (x : Coord) (h : Valid x) : (1225 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 15 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0022 (by decide)
  have hc : ps5_0022.card = 49 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0022 x] at hb
  exact hb

def ps5_0023List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (15, 16), (15, 17), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20),
   (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0023 : Finset (Fin 29 × Fin 29) := ps5_0023List.toFinset

theorem tel_rank5_0023 (x : Coord) : sumDist x ps5_0023 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 14 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0023]
  rw [List.sum_toFinset _ (by decide : ps5_0023List.Nodup)]
  norm_num [ps5_0023List]
  <;> ring

theorem rank5_0023 (x : Coord) (h : Valid x) : (1431 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 14 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0023 (by decide)
  have hc : ps5_0023.card = 53 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0023 x] at hb
  exact hb


end LeapsInBounds.Proofs.Golomb586Case5Direct
