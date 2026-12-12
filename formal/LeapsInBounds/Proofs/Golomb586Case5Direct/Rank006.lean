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

def ps5_0048List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (17, 18), (17, 19),
   (18, 19), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0048 : Finset (Fin 29 × Fin 29) := ps5_0048List.toFinset

theorem tel_rank5_0048 (x : Coord) : sumDist x ps5_0048 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 16 + (-2 : ℤ) * x 18 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0048]
  rw [List.sum_toFinset _ (by decide : ps5_0048List.Nodup)]
  norm_num [ps5_0048List]
  <;> ring

theorem rank5_0048 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 16 + (-2 : ℤ) * x 18 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0048 (by decide)
  have hc : ps5_0048.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0048 x] at hb
  exact hb

def ps5_0049List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0049 : Finset (Fin 29 × Fin 29) := ps5_0049List.toFinset

theorem tel_rank5_0049 (x : Coord) : sumDist x ps5_0049 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (-1 : ℤ) * x 18 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0049]
  rw [List.sum_toFinset _ (by decide : ps5_0049List.Nodup)]
  norm_num [ps5_0049List]
  <;> ring

theorem rank5_0049 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (-1 : ℤ) * x 18 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0049 (by decide)
  have hc : ps5_0049.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0049 x] at hb
  exact hb

def ps5_0050List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0050 : Finset (Fin 29 × Fin 29) := ps5_0050List.toFinset

theorem tel_rank5_0050 (x : Coord) : sumDist x ps5_0050 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 18 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0050]
  rw [List.sum_toFinset _ (by decide : ps5_0050List.Nodup)]
  norm_num [ps5_0050List]
  <;> ring

theorem rank5_0050 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 18 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0050 (by decide)
  have hc : ps5_0050.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0050 x] at hb
  exact hb

def ps5_0051List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18),
   (17, 19), (18, 19), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0051 : Finset (Fin 29 × Fin 29) := ps5_0051List.toFinset

theorem tel_rank5_0051 (x : Coord) : sumDist x ps5_0051 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 18 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0051]
  rw [List.sum_toFinset _ (by decide : ps5_0051List.Nodup)]
  norm_num [ps5_0051List]
  <;> ring

theorem rank5_0051 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 18 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0051 (by decide)
  have hc : ps5_0051.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0051 x] at hb
  exact hb

def ps5_0052List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11), (10, 12),
   (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18),
   (17, 18), (17, 19), (18, 19), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0052 : Finset (Fin 29 × Fin 29) := ps5_0052List.toFinset

theorem tel_rank5_0052 (x : Coord) : sumDist x ps5_0052 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0052]
  rw [List.sum_toFinset _ (by decide : ps5_0052List.Nodup)]
  norm_num [ps5_0052List]
  <;> ring

theorem rank5_0052 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 18 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0052 (by decide)
  have hc : ps5_0052.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0052 x] at hb
  exact hb

def ps5_0053List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19),
   (17, 20), (18, 19), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0053 : Finset (Fin 29 × Fin 29) := ps5_0053List.toFinset

theorem tel_rank5_0053 (x : Coord) : sumDist x ps5_0053 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 15 + (-2 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0053]
  rw [List.sum_toFinset _ (by decide : ps5_0053List.Nodup)]
  norm_num [ps5_0053List]
  <;> ring

theorem rank5_0053 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 15 + (-2 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0053 (by decide)
  have hc : ps5_0053.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0053 x] at hb
  exact hb

def ps5_0054List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18),
   (17, 19), (17, 20), (18, 19), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0054 : Finset (Fin 29 × Fin 29) := ps5_0054List.toFinset

theorem tel_rank5_0054 (x : Coord) : sumDist x ps5_0054 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0054]
  rw [List.sum_toFinset _ (by decide : ps5_0054List.Nodup)]
  norm_num [ps5_0054List]
  <;> ring

theorem rank5_0054 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 17 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (2 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0054 (by decide)
  have hc : ps5_0054.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0054 x] at hb
  exact hb

def ps5_0055List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27),
   (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0055 : Finset (Fin 29 × Fin 29) := ps5_0055List.toFinset

theorem tel_rank5_0055 (x : Coord) : sumDist x ps5_0055 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0055]
  rw [List.sum_toFinset _ (by decide : ps5_0055List.Nodup)]
  norm_num [ps5_0055List]
  <;> ring

theorem rank5_0055 (x : Coord) (h : Valid x) : (1540 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0055 (by decide)
  have hc : ps5_0055.card = 55 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0055 x] at hb
  exact hb


end LeapsInBounds.Proofs.Golomb586Case5Direct
