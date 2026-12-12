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

def ps5_0032List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (12, 13),
   (12, 14), (13, 14), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20),
   (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0032 : Finset (Fin 29 × Fin 29) := ps5_0032List.toFinset

theorem tel_rank5_0032 (x : Coord) : sumDist x ps5_0032 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 15 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0032]
  rw [List.sum_toFinset _ (by decide : ps5_0032List.Nodup)]
  norm_num [ps5_0032List]
  <;> ring

theorem rank5_0032 (x : Coord) (h : Valid x) : (1431 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 15 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0032 (by decide)
  have hc : ps5_0032.card = 53 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0032 x] at hb
  exact hb

def ps5_0033List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0033 : Finset (Fin 29 × Fin 29) := ps5_0033List.toFinset

theorem tel_rank5_0033 (x : Coord) : sumDist x ps5_0033 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 13 + (-1 : ℤ) * x 15 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0033]
  rw [List.sum_toFinset _ (by decide : ps5_0033List.Nodup)]
  norm_num [ps5_0033List]
  <;> ring

theorem rank5_0033 (x : Coord) (h : Valid x) : (1485 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 13 + (-1 : ℤ) * x 15 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0033 (by decide)
  have hc : ps5_0033.card = 54 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0033 x] at hb
  exact hb

def ps5_0034List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 12), (11, 13), (12, 13),
   (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20),
   (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0034 : Finset (Fin 29 × Fin 29) := ps5_0034List.toFinset

theorem tel_rank5_0034 (x : Coord) : sumDist x ps5_0034 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0034]
  rw [List.sum_toFinset _ (by decide : ps5_0034List.Nodup)]
  norm_num [ps5_0034List]
  <;> ring

theorem rank5_0034 (x : Coord) (h : Valid x) : (1431 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0034 (by decide)
  have hc : ps5_0034.card = 53 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0034 x] at hb
  exact hb

def ps5_0035List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 12), (11, 13),
   (12, 13), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0035 : Finset (Fin 29 × Fin 29) := ps5_0035List.toFinset

theorem tel_rank5_0035 (x : Coord) : sumDist x ps5_0035 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0035]
  rw [List.sum_toFinset _ (by decide : ps5_0035List.Nodup)]
  norm_num [ps5_0035List]
  <;> ring

theorem rank5_0035 (x : Coord) (h : Valid x) : (1485 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0035 (by decide)
  have hc : ps5_0035.card = 54 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0035 x] at hb
  exact hb

def ps5_0036List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0036 : Finset (Fin 29 × Fin 29) := ps5_0036List.toFinset

theorem tel_rank5_0036 (x : Coord) : sumDist x ps5_0036 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 12 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0036]
  rw [List.sum_toFinset _ (by decide : ps5_0036List.Nodup)]
  norm_num [ps5_0036List]
  <;> ring

theorem rank5_0036 (x : Coord) (h : Valid x) : (1485 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 12 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0036 (by decide)
  have hc : ps5_0036.card = 54 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0036 x] at hb
  exact hb

def ps5_0037List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27),
   (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0037 : Finset (Fin 29 × Fin 29) := ps5_0037List.toFinset

theorem tel_rank5_0037 (x : Coord) : sumDist x ps5_0037 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 12 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0037]
  rw [List.sum_toFinset _ (by decide : ps5_0037List.Nodup)]
  norm_num [ps5_0037List]
  <;> ring

theorem rank5_0037 (x : Coord) (h : Valid x) : (1540 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 12 + (-1 : ℤ) * x 14 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0037 (by decide)
  have hc : ps5_0037.card = 55 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0037 x] at hb
  exact hb

def ps5_0038List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (12, 13),
   (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19),
   (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0038 : Finset (Fin 29 × Fin 29) := ps5_0038List.toFinset

theorem tel_rank5_0038 (x : Coord) : sumDist x ps5_0038 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0038]
  rw [List.sum_toFinset _ (by decide : ps5_0038List.Nodup)]
  norm_num [ps5_0038List]
  <;> ring

theorem rank5_0038 (x : Coord) (h : Valid x) : (1485 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0038 (by decide)
  have hc : ps5_0038.card = 54 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0038 x] at hb
  exact hb

def ps5_0039List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27),
   (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0039 : Finset (Fin 29 × Fin 29) := ps5_0039List.toFinset

theorem tel_rank5_0039 (x : Coord) : sumDist x ps5_0039 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0039]
  rw [List.sum_toFinset _ (by decide : ps5_0039List.Nodup)]
  norm_num [ps5_0039List]
  <;> ring

theorem rank5_0039 (x : Coord) (h : Valid x) : (1540 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0039 (by decide)
  have hc : ps5_0039.card = 55 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0039 x] at hb
  exact hb


end LeapsInBounds.Proofs.Golomb586Case5Direct
