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

def ps_048List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (9, 10),
   (17, 18), (18, 19), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_048 : Finset (Fin 29 × Fin 29) := ps_048List.toFinset

theorem tel_rank_048 (x : Coord) : sumDist x ps_048 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_048]
  rw [List.sum_toFinset _ (by decide : ps_048List.Nodup)]
  norm_num [ps_048List]
  <;> ring

theorem rank_048 (x : Coord) (h : Valid x) : (153 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_048 (by decide)
  have hc : ps_048.card = 17 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_048 x] at hb
  exact hb

def ps_049List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (9, 10), (10, 11),
   (17, 18), (18, 19), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_049 : Finset (Fin 29 × Fin 29) := ps_049List.toFinset

theorem tel_rank_049 (x : Coord) : sumDist x ps_049 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_049]
  rw [List.sum_toFinset _ (by decide : ps_049List.Nodup)]
  norm_num [ps_049List]
  <;> ring

theorem rank_049 (x : Coord) (h : Valid x) : (153 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_049 (by decide)
  have hc : ps_049.card = 17 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_049 x] at hb
  exact hb

def ps_050List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (9, 10),
   (10, 11), (17, 18), (18, 19), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_050 : Finset (Fin 29 × Fin 29) := ps_050List.toFinset

theorem tel_rank_050 (x : Coord) : sumDist x ps_050 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_050]
  rw [List.sum_toFinset _ (by decide : ps_050List.Nodup)]
  norm_num [ps_050List]
  <;> ring

theorem rank_050 (x : Coord) (h : Valid x) : (171 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_050 (by decide)
  have hc : ps_050.card = 18 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_050 x] at hb
  exact hb

def ps_051List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (8, 9),
   (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17),
   (17, 18), (18, 19), (19, 20), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_051 : Finset (Fin 29 × Fin 29) := ps_051List.toFinset

theorem tel_rank_051 (x : Coord) : sumDist x ps_051 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 20 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_051]
  rw [List.sum_toFinset _ (by decide : ps_051List.Nodup)]
  norm_num [ps_051List]
  <;> ring

theorem rank_051 (x : Coord) (h : Valid x) : (351 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 20 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_051 (by decide)
  have hc : ps_051.card = 26 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_051 x] at hb
  exact hb

def ps_052List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (5, 6), (6, 7),
   (7, 8), (20, 21), (22, 23), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_052 : Finset (Fin 29 × Fin 29) := ps_052List.toFinset

theorem tel_rank_052 (x : Coord) : sumDist x ps_052 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_052]
  rw [List.sum_toFinset _ (by decide : ps_052List.Nodup)]
  norm_num [ps_052List]
  <;> ring

theorem rank_052 (x : Coord) (h : Valid x) : (171 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_052 (by decide)
  have hc : ps_052.card = 18 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_052 x] at hb
  exact hb

def ps_053List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (5, 6), (6, 7),
   (7, 8), (20, 21), (21, 22), (22, 23), (24, 25), (25, 26), (25, 27), (25, 28),
   (26, 27), (26, 28), (27, 28)]
def ps_053 : Finset (Fin 29 × Fin 29) := ps_053List.toFinset

theorem tel_rank_053 (x : Coord) : sumDist x ps_053 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_053]
  rw [List.sum_toFinset _ (by decide : ps_053List.Nodup)]
  norm_num [ps_053List]
  <;> ring

theorem rank_053 (x : Coord) (h : Valid x) : (190 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_053 (by decide)
  have hc : ps_053.card = 19 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_053 x] at hb
  exact hb

def ps_054List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (5, 6), (6, 7),
   (7, 8), (18, 19), (20, 21), (21, 22), (22, 23), (24, 25), (25, 26), (25, 27),
   (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_054 : Finset (Fin 29 × Fin 29) := ps_054List.toFinset

theorem tel_rank_054 (x : Coord) : sumDist x ps_054 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_054]
  rw [List.sum_toFinset _ (by decide : ps_054List.Nodup)]
  norm_num [ps_054List]
  <;> ring

theorem rank_054 (x : Coord) (h : Valid x) : (210 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 5 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_054 (by decide)
  have hc : ps_054.card = 20 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_054 x] at hb
  exact hb

def ps_055List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15),
   (15, 16), (16, 17), (18, 19), (19, 20), (20, 21), (23, 24), (24, 25), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_055 : Finset (Fin 29 × Fin 29) := ps_055List.toFinset

theorem tel_rank_055 (x : Coord) : sumDist x ps_055 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_055]
  rw [List.sum_toFinset _ (by decide : ps_055List.Nodup)]
  norm_num [ps_055List]
  <;> ring

theorem rank_055 (x : Coord) (h : Valid x) : (435 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_055 (by decide)
  have hc : ps_055.card = 29 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_055 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
