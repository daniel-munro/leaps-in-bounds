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

def ps_032List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (8, 9), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_032 : Finset (Fin 29 × Fin 29) := ps_032List.toFinset

theorem tel_rank_032 (x : Coord) : sumDist x ps_032 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_032]
  rw [List.sum_toFinset _ (by decide : ps_032List.Nodup)]
  norm_num [ps_032List]
  <;> ring

theorem rank_032 (x : Coord) (h : Valid x) : (300 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_032 (by decide)
  have hc : ps_032.card = 24 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_032 x] at hb
  exact hb

def ps_033List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4),
   (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (18, 19), (19, 20), (20, 21),
   (21, 22), (22, 23), (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_033 : Finset (Fin 29 × Fin 29) := ps_033List.toFinset

theorem tel_rank_033 (x : Coord) : sumDist x ps_033 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_033]
  rw [List.sum_toFinset _ (by decide : ps_033List.Nodup)]
  norm_num [ps_033List]
  <;> ring

theorem rank_033 (x : Coord) (h : Valid x) : (325 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_033 (by decide)
  have hc : ps_033.card = 25 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_033 x] at hb
  exact hb

def ps_034List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (9, 10), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_034 : Finset (Fin 29 × Fin 29) := ps_034List.toFinset

theorem tel_rank_034 (x : Coord) : sumDist x ps_034 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_034]
  rw [List.sum_toFinset _ (by decide : ps_034List.Nodup)]
  norm_num [ps_034List]
  <;> ring

theorem rank_034 (x : Coord) (h : Valid x) : (300 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_034 (by decide)
  have hc : ps_034.card = 24 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_034 x] at hb
  exact hb

def ps_035List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (10, 11), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_035 : Finset (Fin 29 × Fin 29) := ps_035List.toFinset

theorem tel_rank_035 (x : Coord) : sumDist x ps_035 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_035]
  rw [List.sum_toFinset _ (by decide : ps_035List.Nodup)]
  norm_num [ps_035List]
  <;> ring

theorem rank_035 (x : Coord) (h : Valid x) : (300 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_035 (by decide)
  have hc : ps_035.card = 24 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_035 x] at hb
  exact hb

def ps_036List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (18, 19), (19, 20),
   (20, 21), (21, 22), (22, 23), (23, 24), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_036 : Finset (Fin 29 × Fin 29) := ps_036List.toFinset

theorem tel_rank_036 (x : Coord) : sumDist x ps_036 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_036]
  rw [List.sum_toFinset _ (by decide : ps_036List.Nodup)]
  norm_num [ps_036List]
  <;> ring

theorem rank_036 (x : Coord) (h : Valid x) : (351 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_036 (by decide)
  have hc : ps_036.card = 26 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_036 x] at hb
  exact hb

def ps_037List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_037 : Finset (Fin 29 × Fin 29) := ps_037List.toFinset

theorem tel_rank_037 (x : Coord) : sumDist x ps_037 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_037]
  rw [List.sum_toFinset _ (by decide : ps_037List.Nodup)]
  norm_num [ps_037List]
  <;> ring

theorem rank_037 (x : Coord) (h : Valid x) : (300 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_037 (by decide)
  have hc : ps_037.card = 24 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_037 x] at hb
  exact hb

def ps_038List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14),
   (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_038 : Finset (Fin 29 × Fin 29) := ps_038List.toFinset

theorem tel_rank_038 (x : Coord) : sumDist x ps_038 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_038]
  rw [List.sum_toFinset _ (by decide : ps_038List.Nodup)]
  norm_num [ps_038List]
  <;> ring

theorem rank_038 (x : Coord) (h : Valid x) : (528 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_038 (by decide)
  have hc : ps_038.card = 32 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_038 x] at hb
  exact hb

def ps_039List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13),
   (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21),
   (21, 22), (22, 23), (23, 24), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_039 : Finset (Fin 29 × Fin 29) := ps_039List.toFinset

theorem tel_rank_039 (x : Coord) : sumDist x ps_039 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_039]
  rw [List.sum_toFinset _ (by decide : ps_039List.Nodup)]
  norm_num [ps_039List]
  <;> ring

theorem rank_039 (x : Coord) (h : Valid x) : (561 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_039 (by decide)
  have hc : ps_039.card = 33 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_039 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
