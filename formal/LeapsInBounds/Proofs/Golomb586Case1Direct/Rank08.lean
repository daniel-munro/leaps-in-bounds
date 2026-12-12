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

def ps_064List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (17, 18), (19, 20), (20, 21), (21, 22), (22, 23),
   (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_064 : Finset (Fin 29 × Fin 29) := ps_064List.toFinset

theorem tel_rank_064 (x : Coord) : sumDist x ps_064 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_064]
  rw [List.sum_toFinset _ (by decide : ps_064List.Nodup)]
  norm_num [ps_064List]
  <;> ring

theorem rank_064 (x : Coord) (h : Valid x) : (300 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 19 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_064 (by decide)
  have hc : ps_064.card = 24 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_064 x] at hb
  exact hb

def ps_065List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (18, 19), (19, 20), (20, 21), (21, 22), (22, 23),
   (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_065 : Finset (Fin 29 × Fin 29) := ps_065List.toFinset

theorem tel_rank_065 (x : Coord) : sumDist x ps_065 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_065]
  rw [List.sum_toFinset _ (by decide : ps_065List.Nodup)]
  norm_num [ps_065List]
  <;> ring

theorem rank_065 (x : Coord) (h : Valid x) : (300 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_065 (by decide)
  have hc : ps_065.card = 24 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_065 x] at hb
  exact hb

def ps_066List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (10, 11), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_066 : Finset (Fin 29 × Fin 29) := ps_066List.toFinset

theorem tel_rank_066 (x : Coord) : sumDist x ps_066 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_066]
  rw [List.sum_toFinset _ (by decide : ps_066List.Nodup)]
  norm_num [ps_066List]
  <;> ring

theorem rank_066 (x : Coord) (h : Valid x) : (325 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_066 (by decide)
  have hc : ps_066.card = 25 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_066 x] at hb
  exact hb

def ps_067List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_067 : Finset (Fin 29 × Fin 29) := ps_067List.toFinset

theorem tel_rank_067 (x : Coord) : sumDist x ps_067 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_067]
  rw [List.sum_toFinset _ (by decide : ps_067List.Nodup)]
  norm_num [ps_067List]
  <;> ring

theorem rank_067 (x : Coord) (h : Valid x) : (325 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_067 (by decide)
  have hc : ps_067.card = 25 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_067 x] at hb
  exact hb

def ps_068List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14),
   (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_068 : Finset (Fin 29 × Fin 29) := ps_068List.toFinset

theorem tel_rank_068 (x : Coord) : sumDist x ps_068 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_068]
  rw [List.sum_toFinset _ (by decide : ps_068List.Nodup)]
  norm_num [ps_068List]
  <;> ring

theorem rank_068 (x : Coord) (h : Valid x) : (561 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_068 (by decide)
  have hc : ps_068.card = 33 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_068 x] at hb
  exact hb

def ps_069List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13),
   (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21),
   (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_069 : Finset (Fin 29 × Fin 29) := ps_069List.toFinset

theorem tel_rank_069 (x : Coord) : sumDist x ps_069 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_069]
  rw [List.sum_toFinset _ (by decide : ps_069List.Nodup)]
  norm_num [ps_069List]
  <;> ring

theorem rank_069 (x : Coord) (h : Valid x) : (595 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_069 (by decide)
  have hc : ps_069.card = 34 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_069 x] at hb
  exact hb

def ps_070List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4),
   (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12),
   (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20),
   (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28),
   (26, 27), (26, 28), (27, 28)]
def ps_070 : Finset (Fin 29 × Fin 29) := ps_070List.toFinset

theorem tel_rank_070 (x : Coord) : sumDist x ps_070 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_070]
  rw [List.sum_toFinset _ (by decide : ps_070List.Nodup)]
  norm_num [ps_070List]
  <;> ring

theorem rank_070 (x : Coord) (h : Valid x) : (630 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_070 (by decide)
  have hc : ps_070.card = 35 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_070 x] at hb
  exact hb

def ps_071List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
   (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18),
   (18, 19), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_071 : Finset (Fin 29 × Fin 29) := ps_071List.toFinset

theorem tel_rank_071 (x : Coord) : sumDist x ps_071 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_071]
  rw [List.sum_toFinset _ (by decide : ps_071List.Nodup)]
  norm_num [ps_071List]
  <;> ring

theorem rank_071 (x : Coord) (h : Valid x) : (703 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_071 (by decide)
  have hc : ps_071.card = 37 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_071 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
