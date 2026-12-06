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

def ps_040List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4),
   (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12),
   (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20),
   (20, 21), (21, 22), (22, 23), (23, 24), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_040 : Finset (Fin 29 × Fin 29) := ps_040List.toFinset

theorem tel_rank_040 (x : Coord) : sumDist x ps_040 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_040]
  rw [List.sum_toFinset _ (by decide : ps_040List.Nodup)]
  norm_num [ps_040List]
  <;> ring

theorem rank_040 (x : Coord) (h : Valid x) : (595 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_040 (by decide)
  have hc : ps_040.card = 34 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_040 x] at hb
  exact hb

def ps_041List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
   (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18),
   (18, 19), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (25, 26), (25, 27),
   (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_041 : Finset (Fin 29 × Fin 29) := ps_041List.toFinset

theorem tel_rank_041 (x : Coord) : sumDist x ps_041 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_041]
  rw [List.sum_toFinset _ (by decide : ps_041List.Nodup)]
  norm_num [ps_041List]
  <;> ring

theorem rank_041 (x : Coord) (h : Valid x) : (666 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_041 (by decide)
  have hc : ps_041.card = 36 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_041 x] at hb
  exact hb

def ps_042List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (7, 9), (8, 9),
   (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17),
   (17, 18), (18, 19), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_042 : Finset (Fin 29 × Fin 29) := ps_042List.toFinset

theorem tel_rank_042 (x : Coord) : sumDist x ps_042 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_042]
  rw [List.sum_toFinset _ (by decide : ps_042List.Nodup)]
  norm_num [ps_042List]
  <;> ring

theorem rank_042 (x : Coord) (h : Valid x) : (703 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (1 : ℤ) * x 24 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_042 (by decide)
  have hc : ps_042.card = 37 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_042 x] at hb
  exact hb

def ps_043List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (9, 10),
   (10, 11), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_043 : Finset (Fin 29 × Fin 29) := ps_043List.toFinset

theorem tel_rank_043 (x : Coord) : sumDist x ps_043 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_043]
  rw [List.sum_toFinset _ (by decide : ps_043List.Nodup)]
  norm_num [ps_043List]
  <;> ring

theorem rank_043 (x : Coord) (h : Valid x) : (136 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_043 (by decide)
  have hc : ps_043.card = 16 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_043 x] at hb
  exact hb

def ps_044List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (9, 10),
   (17, 18), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_044 : Finset (Fin 29 × Fin 29) := ps_044List.toFinset

theorem tel_rank_044 (x : Coord) : sumDist x ps_044 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_044]
  rw [List.sum_toFinset _ (by decide : ps_044List.Nodup)]
  norm_num [ps_044List]
  <;> ring

theorem rank_044 (x : Coord) (h : Valid x) : (136 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_044 (by decide)
  have hc : ps_044.card = 16 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_044 x] at hb
  exact hb

def ps_045List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (9, 10),
   (10, 11), (17, 18), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_045 : Finset (Fin 29 × Fin 29) := ps_045List.toFinset

theorem tel_rank_045 (x : Coord) : sumDist x ps_045 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_045]
  rw [List.sum_toFinset _ (by decide : ps_045List.Nodup)]
  norm_num [ps_045List]
  <;> ring

theorem rank_045 (x : Coord) (h : Valid x) : (153 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_045 (by decide)
  have hc : ps_045.card = 17 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_045 x] at hb
  exact hb

def ps_046List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (18, 19),
   (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_046 : Finset (Fin 29 × Fin 29) := ps_046List.toFinset

theorem tel_rank_046 (x : Coord) : sumDist x ps_046 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_046]
  rw [List.sum_toFinset _ (by decide : ps_046List.Nodup)]
  norm_num [ps_046List]
  <;> ring

theorem rank_046 (x : Coord) (h : Valid x) : (120 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_046 (by decide)
  have hc : ps_046.card = 15 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_046 x] at hb
  exact hb

def ps_047List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (9, 10),
   (10, 11), (18, 19), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_047 : Finset (Fin 29 × Fin 29) := ps_047List.toFinset

theorem tel_rank_047 (x : Coord) : sumDist x ps_047 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_047]
  rw [List.sum_toFinset _ (by decide : ps_047List.Nodup)]
  norm_num [ps_047List]
  <;> ring

theorem rank_047 (x : Coord) (h : Valid x) : (153 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_047 (by decide)
  have hc : ps_047.card = 17 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_047 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
