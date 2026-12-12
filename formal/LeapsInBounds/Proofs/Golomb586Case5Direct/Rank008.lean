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

def ps5_0064List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27),
   (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0064 : Finset (Fin 29 × Fin 29) := ps5_0064List.toFinset

theorem tel_rank5_0064 (x : Coord) : sumDist x ps5_0064 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 12 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0064]
  rw [List.sum_toFinset _ (by decide : ps5_0064List.Nodup)]
  norm_num [ps5_0064List]
  <;> ring

theorem rank5_0064 (x : Coord) (h : Valid x) : (1540 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 12 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0064 (by decide)
  have hc : ps5_0064.card = 55 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0064 x] at hb
  exact hb

def ps5_0065List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0065 : Finset (Fin 29 × Fin 29) := ps5_0065List.toFinset

theorem tel_rank5_0065 (x : Coord) : sumDist x ps5_0065 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 12 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0065]
  rw [List.sum_toFinset _ (by decide : ps5_0065List.Nodup)]
  norm_num [ps5_0065List]
  <;> ring

theorem rank5_0065 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 12 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0065 (by decide)
  have hc : ps5_0065.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0065 x] at hb
  exact hb

def ps5_0066List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (12, 13),
   (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27),
   (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0066 : Finset (Fin 29 × Fin 29) := ps5_0066List.toFinset

theorem tel_rank5_0066 (x : Coord) : sumDist x ps5_0066 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0066]
  rw [List.sum_toFinset _ (by decide : ps5_0066List.Nodup)]
  norm_num [ps5_0066List]
  <;> ring

theorem rank5_0066 (x : Coord) (h : Valid x) : (1540 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0066 (by decide)
  have hc : ps5_0066.card = 55 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0066 x] at hb
  exact hb

def ps5_0067List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0067 : Finset (Fin 29 × Fin 29) := ps5_0067List.toFinset

theorem tel_rank5_0067 (x : Coord) : sumDist x ps5_0067 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0067]
  rw [List.sum_toFinset _ (by decide : ps5_0067List.Nodup)]
  norm_num [ps5_0067List]
  <;> ring

theorem rank5_0067 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0067 (by decide)
  have hc : ps5_0067.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0067 x] at hb
  exact hb

def ps5_0068List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0068 : Finset (Fin 29 × Fin 29) := ps5_0068List.toFinset

theorem tel_rank5_0068 (x : Coord) : sumDist x ps5_0068 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0068]
  rw [List.sum_toFinset _ (by decide : ps5_0068List.Nodup)]
  norm_num [ps5_0068List]
  <;> ring

theorem rank5_0068 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0068 (by decide)
  have hc : ps5_0068.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0068 x] at hb
  exact hb

def ps5_0069List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11), (10, 12),
   (11, 12), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18),
   (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0069 : Finset (Fin 29 × Fin 29) := ps5_0069List.toFinset

theorem tel_rank5_0069 (x : Coord) : sumDist x ps5_0069 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (2 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0069]
  rw [List.sum_toFinset _ (by decide : ps5_0069List.Nodup)]
  norm_num [ps5_0069List]
  <;> ring

theorem rank5_0069 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (2 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0069 (by decide)
  have hc : ps5_0069.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0069 x] at hb
  exact hb

def ps5_0070List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0070 : Finset (Fin 29 × Fin 29) := ps5_0070List.toFinset

theorem tel_rank5_0070 (x : Coord) : sumDist x ps5_0070 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0070]
  rw [List.sum_toFinset _ (by decide : ps5_0070List.Nodup)]
  norm_num [ps5_0070List]
  <;> ring

theorem rank5_0070 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0070 (by decide)
  have hc : ps5_0070.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0070 x] at hb
  exact hb

def ps5_0071List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5),
   (5, 6), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18),
   (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0071 : Finset (Fin 29 × Fin 29) := ps5_0071List.toFinset

theorem tel_rank5_0071 (x : Coord) : sumDist x ps5_0071 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0071]
  rw [List.sum_toFinset _ (by decide : ps5_0071List.Nodup)]
  norm_num [ps5_0071List]
  <;> ring

theorem rank5_0071 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (1 : ℤ) * x 3 + (3 : ℤ) * x 4 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0071 (by decide)
  have hc : ps5_0071.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0071 x] at hb
  exact hb


end LeapsInBounds.Proofs.Golomb586Case5Direct
