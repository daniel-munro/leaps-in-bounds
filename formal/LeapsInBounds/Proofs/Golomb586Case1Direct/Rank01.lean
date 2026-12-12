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

def ps_008List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (9, 10),
   (10, 11), (18, 19), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_008 : Finset (Fin 29 × Fin 29) := ps_008List.toFinset

theorem tel_rank_008 (x : Coord) : sumDist x ps_008 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_008]
  rw [List.sum_toFinset _ (by decide : ps_008List.Nodup)]
  norm_num [ps_008List]
  <;> ring

theorem rank_008 (x : Coord) (h : Valid x) : (136 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_008 (by decide)
  have hc : ps_008.card = 16 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_008 x] at hb
  exact hb

def ps_009List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (6, 7), (7, 8),
   (20, 21), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_009 : Finset (Fin 29 × Fin 29) := ps_009List.toFinset

theorem tel_rank_009 (x : Coord) : sumDist x ps_009 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_009]
  rw [List.sum_toFinset _ (by decide : ps_009List.Nodup)]
  norm_num [ps_009List]
  <;> ring

theorem rank_009 (x : Coord) (h : Valid x) : (120 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_009 (by decide)
  have hc : ps_009.card = 15 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_009 x] at hb
  exact hb

def ps_010List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (6, 7), (7, 8),
   (18, 19), (20, 21), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_010 : Finset (Fin 29 × Fin 29) := ps_010List.toFinset

theorem tel_rank_010 (x : Coord) : sumDist x ps_010 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_010]
  rw [List.sum_toFinset _ (by decide : ps_010List.Nodup)]
  norm_num [ps_010List]
  <;> ring

theorem rank_010 (x : Coord) (h : Valid x) : (136 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_010 (by decide)
  have hc : ps_010.card = 16 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_010 x] at hb
  exact hb

def ps_011List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (6, 7),
   (7, 8), (18, 19), (20, 21), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_011 : Finset (Fin 29 × Fin 29) := ps_011List.toFinset

theorem tel_rank_011 (x : Coord) : sumDist x ps_011 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_011]
  rw [List.sum_toFinset _ (by decide : ps_011List.Nodup)]
  norm_num [ps_011List]
  <;> ring

theorem rank_011 (x : Coord) (h : Valid x) : (153 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_011 (by decide)
  have hc : ps_011.card = 17 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_011 x] at hb
  exact hb

def ps_012List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14),
   (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_012 : Finset (Fin 29 × Fin 29) := ps_012List.toFinset

theorem tel_rank_012 (x : Coord) : sumDist x ps_012 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_012]
  rw [List.sum_toFinset _ (by decide : ps_012List.Nodup)]
  norm_num [ps_012List]
  <;> ring

theorem rank_012 (x : Coord) (h : Valid x) : (435 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 21 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_012 (by decide)
  have hc : ps_012.card = 29 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_012 x] at hb
  exact hb

def ps_013List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (6, 7), (7, 8),
   (20, 21), (21, 22), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_013 : Finset (Fin 29 × Fin 29) := ps_013List.toFinset

theorem tel_rank_013 (x : Coord) : sumDist x ps_013 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_013]
  rw [List.sum_toFinset _ (by decide : ps_013List.Nodup)]
  norm_num [ps_013List]
  <;> ring

theorem rank_013 (x : Coord) (h : Valid x) : (136 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_013 (by decide)
  have hc : ps_013.card = 16 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_013 x] at hb
  exact hb

def ps_014List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (6, 7),
   (7, 8), (20, 21), (21, 22), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_014 : Finset (Fin 29 × Fin 29) := ps_014List.toFinset

theorem tel_rank_014 (x : Coord) : sumDist x ps_014 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_014]
  rw [List.sum_toFinset _ (by decide : ps_014List.Nodup)]
  norm_num [ps_014List]
  <;> ring

theorem rank_014 (x : Coord) (h : Valid x) : (153 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_014 (by decide)
  have hc : ps_014.card = 17 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_014 x] at hb
  exact hb

def ps_015List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (6, 7), (7, 8),
   (18, 19), (20, 21), (21, 22), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_015 : Finset (Fin 29 × Fin 29) := ps_015List.toFinset

theorem tel_rank_015 (x : Coord) : sumDist x ps_015 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_015]
  rw [List.sum_toFinset _ (by decide : ps_015List.Nodup)]
  norm_num [ps_015List]
  <;> ring

theorem rank_015 (x : Coord) (h : Valid x) : (153 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_015 (by decide)
  have hc : ps_015.card = 17 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_015 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
