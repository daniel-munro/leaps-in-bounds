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

def ps_056List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15),
   (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (23, 24), (24, 25),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_056 : Finset (Fin 29 × Fin 29) := ps_056List.toFinset

theorem tel_rank_056 (x : Coord) : sumDist x ps_056 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_056]
  rw [List.sum_toFinset _ (by decide : ps_056List.Nodup)]
  norm_num [ps_056List]
  <;> ring

theorem rank_056 (x : Coord) (h : Valid x) : (465 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_056 (by decide)
  have hc : ps_056.card = 30 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_056 x] at hb
  exact hb

def ps_057List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12),
   (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20),
   (20, 21), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_057 : Finset (Fin 29 × Fin 29) := ps_057List.toFinset

theorem tel_rank_057 (x : Coord) : sumDist x ps_057 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_057]
  rw [List.sum_toFinset _ (by decide : ps_057List.Nodup)]
  norm_num [ps_057List]
  <;> ring

theorem rank_057 (x : Coord) (h : Valid x) : (561 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_057 (by decide)
  have hc : ps_057.card = 33 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_057 x] at hb
  exact hb

def ps_058List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15),
   (15, 16), (16, 17), (18, 19), (19, 20), (20, 21), (21, 22), (23, 24), (24, 25),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_058 : Finset (Fin 29 × Fin 29) := ps_058List.toFinset

theorem tel_rank_058 (x : Coord) : sumDist x ps_058 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_058]
  rw [List.sum_toFinset _ (by decide : ps_058List.Nodup)]
  norm_num [ps_058List]
  <;> ring

theorem rank_058 (x : Coord) (h : Valid x) : (465 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_058 (by decide)
  have hc : ps_058.card = 30 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_058 x] at hb
  exact hb

def ps_059List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15),
   (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22), (23, 24),
   (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_059 : Finset (Fin 29 × Fin 29) := ps_059List.toFinset

theorem tel_rank_059 (x : Coord) : sumDist x ps_059 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_059]
  rw [List.sum_toFinset _ (by decide : ps_059List.Nodup)]
  norm_num [ps_059List]
  <;> ring

theorem rank_059 (x : Coord) (h : Valid x) : (496 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_059 (by decide)
  have hc : ps_059.card = 31 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_059 x] at hb
  exact hb

def ps_060List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4),
   (4, 5), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14),
   (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22),
   (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_060 : Finset (Fin 29 × Fin 29) := ps_060List.toFinset

theorem tel_rank_060 (x : Coord) : sumDist x ps_060 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_060]
  rw [List.sum_toFinset _ (by decide : ps_060List.Nodup)]
  norm_num [ps_060List]
  <;> ring

theorem rank_060 (x : Coord) (h : Valid x) : (528 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_060 (by decide)
  have hc : ps_060.card = 32 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_060 x] at hb
  exact hb

def ps_061List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (18, 19), (19, 20), (20, 21), (22, 23), (23, 24),
   (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_061 : Finset (Fin 29 × Fin 29) := ps_061List.toFinset

theorem tel_rank_061 (x : Coord) : sumDist x ps_061 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_061]
  rw [List.sum_toFinset _ (by decide : ps_061List.Nodup)]
  norm_num [ps_061List]
  <;> ring

theorem rank_061 (x : Coord) (h : Valid x) : (276 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_061 (by decide)
  have hc : ps_061.card = 23 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_061 x] at hb
  exact hb

def ps_062List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (17, 18), (18, 19), (19, 20), (20, 21), (22, 23),
   (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_062 : Finset (Fin 29 × Fin 29) := ps_062List.toFinset

theorem tel_rank_062 (x : Coord) : sumDist x ps_062 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_062]
  rw [List.sum_toFinset _ (by decide : ps_062List.Nodup)]
  norm_num [ps_062List]
  <;> ring

theorem rank_062 (x : Coord) (h : Valid x) : (300 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 22 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_062 (by decide)
  have hc : ps_062.card = 24 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_062 x] at hb
  exact hb

def ps_063List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24),
   (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_063 : Finset (Fin 29 × Fin 29) := ps_063List.toFinset

theorem tel_rank_063 (x : Coord) : sumDist x ps_063 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 19 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_063]
  rw [List.sum_toFinset _ (by decide : ps_063List.Nodup)]
  norm_num [ps_063List]
  <;> ring

theorem rank_063 (x : Coord) (h : Valid x) : (276 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 19 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_063 (by decide)
  have hc : ps_063.card = 23 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_063 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
