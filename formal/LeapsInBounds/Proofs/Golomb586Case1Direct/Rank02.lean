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

def ps_016List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (6, 7),
   (7, 8), (18, 19), (20, 21), (21, 22), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_016 : Finset (Fin 29 × Fin 29) := ps_016List.toFinset

theorem tel_rank_016 (x : Coord) : sumDist x ps_016 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_016]
  rw [List.sum_toFinset _ (by decide : ps_016List.Nodup)]
  norm_num [ps_016List]
  <;> ring

theorem rank_016 (x : Coord) (h : Valid x) : (171 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_016 (by decide)
  have hc : ps_016.card = 18 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_016 x] at hb
  exact hb

def ps_017List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (5, 6), (6, 7),
   (7, 8), (20, 21), (22, 23), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_017 : Finset (Fin 29 × Fin 29) := ps_017List.toFinset

theorem tel_rank_017 (x : Coord) : sumDist x ps_017 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_017]
  rw [List.sum_toFinset _ (by decide : ps_017List.Nodup)]
  norm_num [ps_017List]
  <;> ring

theorem rank_017 (x : Coord) (h : Valid x) : (153 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_017 (by decide)
  have hc : ps_017.card = 17 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_017 x] at hb
  exact hb

def ps_018List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (5, 6), (6, 7),
   (7, 8), (18, 19), (20, 21), (22, 23), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_018 : Finset (Fin 29 × Fin 29) := ps_018List.toFinset

theorem tel_rank_018 (x : Coord) : sumDist x ps_018 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_018]
  rw [List.sum_toFinset _ (by decide : ps_018List.Nodup)]
  norm_num [ps_018List]
  <;> ring

theorem rank_018 (x : Coord) (h : Valid x) : (171 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_018 (by decide)
  have hc : ps_018.card = 18 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_018 x] at hb
  exact hb

def ps_019List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (5, 6),
   (6, 7), (7, 8), (18, 19), (20, 21), (22, 23), (25, 26), (25, 27), (25, 28),
   (26, 27), (26, 28), (27, 28)]
def ps_019 : Finset (Fin 29 × Fin 29) := ps_019List.toFinset

theorem tel_rank_019 (x : Coord) : sumDist x ps_019 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_019]
  rw [List.sum_toFinset _ (by decide : ps_019List.Nodup)]
  norm_num [ps_019List]
  <;> ring

theorem rank_019 (x : Coord) (h : Valid x) : (190 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_019 (by decide)
  have hc : ps_019.card = 19 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_019 x] at hb
  exact hb

def ps_020List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (5, 6), (6, 7),
   (7, 8), (20, 21), (21, 22), (22, 23), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_020 : Finset (Fin 29 × Fin 29) := ps_020List.toFinset

theorem tel_rank_020 (x : Coord) : sumDist x ps_020 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_020]
  rw [List.sum_toFinset _ (by decide : ps_020List.Nodup)]
  norm_num [ps_020List]
  <;> ring

theorem rank_020 (x : Coord) (h : Valid x) : (171 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_020 (by decide)
  have hc : ps_020.card = 18 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_020 x] at hb
  exact hb

def ps_021List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (5, 6), (6, 7),
   (7, 8), (18, 19), (20, 21), (21, 22), (22, 23), (25, 26), (25, 27), (25, 28),
   (26, 27), (26, 28), (27, 28)]
def ps_021 : Finset (Fin 29 × Fin 29) := ps_021List.toFinset

theorem tel_rank_021 (x : Coord) : sumDist x ps_021 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_021]
  rw [List.sum_toFinset _ (by decide : ps_021List.Nodup)]
  norm_num [ps_021List]
  <;> ring

theorem rank_021 (x : Coord) (h : Valid x) : (190 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_021 (by decide)
  have hc : ps_021.card = 19 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_021 x] at hb
  exact hb

def ps_022List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (5, 6),
   (6, 7), (7, 8), (18, 19), (20, 21), (21, 22), (22, 23), (25, 26), (25, 27),
   (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_022 : Finset (Fin 29 × Fin 29) := ps_022List.toFinset

theorem tel_rank_022 (x : Coord) : sumDist x ps_022 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_022]
  rw [List.sum_toFinset _ (by decide : ps_022List.Nodup)]
  norm_num [ps_022List]
  <;> ring

theorem rank_022 (x : Coord) (h : Valid x) : (210 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_022 (by decide)
  have hc : ps_022.card = 20 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_022 x] at hb
  exact hb

def ps_023List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4),
   (5, 6), (6, 7), (7, 8), (18, 19), (20, 21), (21, 22), (22, 23), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_023 : Finset (Fin 29 × Fin 29) := ps_023List.toFinset

theorem tel_rank_023 (x : Coord) : sumDist x ps_023 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (2 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_023]
  rw [List.sum_toFinset _ (by decide : ps_023List.Nodup)]
  norm_num [ps_023List]
  <;> ring

theorem rank_023 (x : Coord) (h : Valid x) : (231 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (2 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_023 (by decide)
  have hc : ps_023.card = 21 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_023 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
