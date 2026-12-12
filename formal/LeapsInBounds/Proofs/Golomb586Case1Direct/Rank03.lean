/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Core
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def ps_024List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (19, 20), (20, 21), (22, 23), (23, 24), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_024 : Finset (Fin 29 × Fin 29) := ps_024List.toFinset

theorem tel_rank_024 (x : Coord) : sumDist x ps_024 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_024]
  rw [List.sum_toFinset _ (by decide : ps_024List.Nodup)]
  norm_num [ps_024List]
  <;> ring

theorem rank_024 (x : Coord) (h : Valid x) : (231 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_024 (by decide)
  have hc : ps_024.card = 21 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_024 x] at hb
  exact hb

def ps_025List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (18, 19), (19, 20), (20, 21), (22, 23), (23, 24),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_025 : Finset (Fin 29 × Fin 29) := ps_025List.toFinset

theorem tel_rank_025 (x : Coord) : sumDist x ps_025 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_025]
  rw [List.sum_toFinset _ (by decide : ps_025List.Nodup)]
  norm_num [ps_025List]
  <;> ring

theorem rank_025 (x : Coord) (h : Valid x) : (253 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_025 (by decide)
  have hc : ps_025.card = 22 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_025 x] at hb
  exact hb

def ps_026List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (8, 9), (18, 19), (19, 20), (20, 21), (22, 23),
   (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_026 : Finset (Fin 29 × Fin 29) := ps_026List.toFinset

theorem tel_rank_026 (x : Coord) : sumDist x ps_026 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_026]
  rw [List.sum_toFinset _ (by decide : ps_026List.Nodup)]
  norm_num [ps_026List]
  <;> ring

theorem rank_026 (x : Coord) (h : Valid x) : (276 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_026 (by decide)
  have hc : ps_026.card = 23 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_026 x] at hb
  exact hb

def ps_027List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4),
   (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (18, 19), (19, 20), (20, 21),
   (22, 23), (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_027 : Finset (Fin 29 × Fin 29) := ps_027List.toFinset

theorem tel_rank_027 (x : Coord) : sumDist x ps_027 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_027]
  rw [List.sum_toFinset _ (by decide : ps_027List.Nodup)]
  norm_num [ps_027List]
  <;> ring

theorem rank_027 (x : Coord) (h : Valid x) : (300 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_027 (by decide)
  have hc : ps_027.card = 24 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_027 x] at hb
  exact hb

def ps_028List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (10, 11), (18, 19), (19, 20), (20, 21), (22, 23),
   (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_028 : Finset (Fin 29 × Fin 29) := ps_028List.toFinset

theorem tel_rank_028 (x : Coord) : sumDist x ps_028 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_028]
  rw [List.sum_toFinset _ (by decide : ps_028List.Nodup)]
  norm_num [ps_028List]
  <;> ring

theorem rank_028 (x : Coord) (h : Valid x) : (276 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_028 (by decide)
  have hc : ps_028.card = 23 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_028 x] at hb
  exact hb

def ps_029List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_029 : Finset (Fin 29 × Fin 29) := ps_029List.toFinset

theorem tel_rank_029 (x : Coord) : sumDist x ps_029 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_029]
  rw [List.sum_toFinset _ (by decide : ps_029List.Nodup)]
  norm_num [ps_029List]
  <;> ring

theorem rank_029 (x : Coord) (h : Valid x) : (253 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_029 (by decide)
  have hc : ps_029.card = 22 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_029 x] at hb
  exact hb

def ps_030List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (17, 18), (19, 20), (20, 21), (21, 22), (22, 23),
   (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_030 : Finset (Fin 29 × Fin 29) := ps_030List.toFinset

theorem tel_rank_030 (x : Coord) : sumDist x ps_030 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_030]
  rw [List.sum_toFinset _ (by decide : ps_030List.Nodup)]
  norm_num [ps_030List]
  <;> ring

theorem rank_030 (x : Coord) (h : Valid x) : (276 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_030 (by decide)
  have hc : ps_030.card = 23 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_030 x] at hb
  exact hb

def ps_031List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (18, 19), (19, 20), (20, 21), (21, 22), (22, 23),
   (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_031 : Finset (Fin 29 × Fin 29) := ps_031List.toFinset

theorem tel_rank_031 (x : Coord) : sumDist x ps_031 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_031]
  rw [List.sum_toFinset _ (by decide : ps_031List.Nodup)]
  norm_num [ps_031List]
  <;> ring

theorem rank_031 (x : Coord) (h : Valid x) : (276 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_031 (by decide)
  have hc : ps_031.card = 23 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_031 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
