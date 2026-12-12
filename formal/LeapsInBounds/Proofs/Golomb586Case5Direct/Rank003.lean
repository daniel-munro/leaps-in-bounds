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

def ps5_0024List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (12, 13),
   (12, 14), (13, 14), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20),
   (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27),
   (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0024 : Finset (Fin 29 × Fin 29) := ps5_0024List.toFinset

theorem tel_rank5_0024 (x : Coord) : sumDist x ps5_0024 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 15 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0024]
  rw [List.sum_toFinset _ (by decide : ps5_0024List.Nodup)]
  norm_num [ps5_0024List]
  <;> ring

theorem rank5_0024 (x : Coord) (h : Valid x) : (1378 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 15 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0024 (by decide)
  have hc : ps5_0024.card = 52 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0024 x] at hb
  exact hb

def ps5_0025List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0025 : Finset (Fin 29 × Fin 29) := ps5_0025List.toFinset

theorem tel_rank5_0025 (x : Coord) : sumDist x ps5_0025 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0025]
  rw [List.sum_toFinset _ (by decide : ps5_0025List.Nodup)]
  norm_num [ps5_0025List]
  <;> ring

theorem rank5_0025 (x : Coord) (h : Valid x) : (1485 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0025 (by decide)
  have hc : ps5_0025.card = 54 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0025 x] at hb
  exact hb

def ps5_0026List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 12), (11, 13), (12, 13),
   (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20),
   (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27),
   (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0026 : Finset (Fin 29 × Fin 29) := ps5_0026List.toFinset

theorem tel_rank5_0026 (x : Coord) : sumDist x ps5_0026 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0026]
  rw [List.sum_toFinset _ (by decide : ps5_0026List.Nodup)]
  norm_num [ps5_0026List]
  <;> ring

theorem rank5_0026 (x : Coord) (h : Valid x) : (1378 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0026 (by decide)
  have hc : ps5_0026.card = 52 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0026 x] at hb
  exact hb

def ps5_0027List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 12), (11, 13), (12, 13),
   (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20),
   (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0027 : Finset (Fin 29 × Fin 29) := ps5_0027List.toFinset

theorem tel_rank5_0027 (x : Coord) : sumDist x ps5_0027 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 12 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0027]
  rw [List.sum_toFinset _ (by decide : ps5_0027List.Nodup)]
  norm_num [ps5_0027List]
  <;> ring

theorem rank5_0027 (x : Coord) (h : Valid x) : (1431 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 12 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0027 (by decide)
  have hc : ps5_0027.card = 53 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0027 x] at hb
  exact hb

def ps5_0028List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0028 : Finset (Fin 29 × Fin 29) := ps5_0028List.toFinset

theorem tel_rank5_0028 (x : Coord) : sumDist x ps5_0028 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0028]
  rw [List.sum_toFinset _ (by decide : ps5_0028List.Nodup)]
  norm_num [ps5_0028List]
  <;> ring

theorem rank5_0028 (x : Coord) (h : Valid x) : (1485 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0028 (by decide)
  have hc : ps5_0028.card = 54 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0028 x] at hb
  exact hb

def ps5_0029List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27),
   (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0029 : Finset (Fin 29 × Fin 29) := ps5_0029List.toFinset

theorem tel_rank5_0029 (x : Coord) : sumDist x ps5_0029 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0029]
  rw [List.sum_toFinset _ (by decide : ps5_0029List.Nodup)]
  norm_num [ps5_0029List]
  <;> ring

theorem rank5_0029 (x : Coord) (h : Valid x) : (1540 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 15 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0029 (by decide)
  have hc : ps5_0029.card = 55 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0029 x] at hb
  exact hb

def ps5_0030List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 12), (11, 13), (12, 13),
   (12, 14), (13, 14), (13, 15), (14, 15), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20),
   (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0030 : Finset (Fin 29 × Fin 29) := ps5_0030List.toFinset

theorem tel_rank5_0030 (x : Coord) : sumDist x ps5_0030 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 12 + (1 : ℤ) * x 14 + (-1 : ℤ) * x 16 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0030]
  rw [List.sum_toFinset _ (by decide : ps5_0030List.Nodup)]
  norm_num [ps5_0030List]
  <;> ring

theorem rank5_0030 (x : Coord) (h : Valid x) : (1431 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 12 + (1 : ℤ) * x 14 + (-1 : ℤ) * x 16 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0030 (by decide)
  have hc : ps5_0030.card = 53 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0030 x] at hb
  exact hb

def ps5_0031List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0031 : Finset (Fin 29 × Fin 29) := ps5_0031List.toFinset

theorem tel_rank5_0031 (x : Coord) : sumDist x ps5_0031 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 14 + (-1 : ℤ) * x 16 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0031]
  rw [List.sum_toFinset _ (by decide : ps5_0031List.Nodup)]
  norm_num [ps5_0031List]
  <;> ring

theorem rank5_0031 (x : Coord) (h : Valid x) : (1485 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 14 + (-1 : ℤ) * x 16 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0031 (by decide)
  have hc : ps5_0031.card = 54 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0031 x] at hb
  exact hb


end LeapsInBounds.Proofs.Golomb586Case5Direct
