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

def ps5_0008List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (6, 7),
   (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19),
   (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0008 : Finset (Fin 29 × Fin 29) := ps5_0008List.toFinset

theorem tel_rank5_0008 (x : Coord) : sumDist x ps5_0008 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0008]
  rw [List.sum_toFinset _ (by decide : ps5_0008List.Nodup)]
  norm_num [ps5_0008List]
  <;> ring

theorem rank5_0008 (x : Coord) (h : Valid x) : (666 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0008 (by decide)
  have hc : ps5_0008.card = 36 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0008 x] at hb
  exact hb

def ps5_0009List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (6, 7),
   (7, 8), (8, 9), (8, 10), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18),
   (18, 19), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps5_0009 : Finset (Fin 29 × Fin 29) := ps5_0009List.toFinset

theorem tel_rank5_0009 (x : Coord) : sumDist x ps5_0009 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0009]
  rw [List.sum_toFinset _ (by decide : ps5_0009List.Nodup)]
  norm_num [ps5_0009List]
  <;> ring

theorem rank5_0009 (x : Coord) (h : Valid x) : (703 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0009 (by decide)
  have hc : ps5_0009.card = 37 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0009 x] at hb
  exact hb

def ps5_0010List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (6, 7),
   (7, 8), (8, 9), (8, 10), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18),
   (18, 19), (18, 20), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps5_0010 : Finset (Fin 29 × Fin 29) := ps5_0010List.toFinset

theorem tel_rank5_0010 (x : Coord) : sumDist x ps5_0010 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0010]
  rw [List.sum_toFinset _ (by decide : ps5_0010List.Nodup)]
  norm_num [ps5_0010List]
  <;> ring

theorem rank5_0010 (x : Coord) (h : Valid x) : (741 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0010 (by decide)
  have hc : ps5_0010.card = 38 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0010 x] at hb
  exact hb

def ps5_0011List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (6, 7),
   (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17),
   (17, 18), (18, 19), (18, 20), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28),
   (26, 27), (26, 28), (27, 28)]
def ps5_0011 : Finset (Fin 29 × Fin 29) := ps5_0011List.toFinset

theorem tel_rank5_0011 (x : Coord) : sumDist x ps5_0011 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0011]
  rw [List.sum_toFinset _ (by decide : ps5_0011List.Nodup)]
  norm_num [ps5_0011List]
  <;> ring

theorem rank5_0011 (x : Coord) (h : Valid x) : (780 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0011 (by decide)
  have hc : ps5_0011.card = 39 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0011 x] at hb
  exact hb

def ps5_0012List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (6, 7),
   (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17),
   (17, 18), (18, 19), (18, 20), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (25, 26), (25, 27),
   (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0012 : Finset (Fin 29 × Fin 29) := ps5_0012List.toFinset

theorem tel_rank5_0012 (x : Coord) : sumDist x ps5_0012 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0012]
  rw [List.sum_toFinset _ (by decide : ps5_0012List.Nodup)]
  norm_num [ps5_0012List]
  <;> ring

theorem rank5_0012 (x : Coord) (h : Valid x) : (820 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (4 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0012 (by decide)
  have hc : ps5_0012.card = 40 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0012 x] at hb
  exact hb

def ps5_0013List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
   (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21),
   (21, 22), (22, 23), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0013 : Finset (Fin 29 × Fin 29) := ps5_0013List.toFinset

theorem tel_rank5_0013 (x : Coord) : sumDist x ps5_0013 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 23 + (-4 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0013]
  rw [List.sum_toFinset _ (by decide : ps5_0013List.Nodup)]
  norm_num [ps5_0013List]
  <;> ring

theorem rank5_0013 (x : Coord) (h : Valid x) : (666 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 23 + (-4 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0013 (by decide)
  have hc : ps5_0013.card = 36 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0013 x] at hb
  exact hb

def ps5_0014List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
   (8, 10), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20),
   (20, 21), (21, 22), (22, 23), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps5_0014 : Finset (Fin 29 × Fin 29) := ps5_0014List.toFinset

theorem tel_rank5_0014 (x : Coord) : sumDist x ps5_0014 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (1 : ℤ) * x 23 + (-4 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0014]
  rw [List.sum_toFinset _ (by decide : ps5_0014List.Nodup)]
  norm_num [ps5_0014List]
  <;> ring

theorem rank5_0014 (x : Coord) (h : Valid x) : (703 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (1 : ℤ) * x 23 + (-4 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0014 (by decide)
  have hc : ps5_0014.card = 37 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0014 x] at hb
  exact hb

def ps5_0015List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
   (8, 10), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (18, 20),
   (19, 20), (20, 21), (21, 22), (22, 23), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps5_0015 : Finset (Fin 29 × Fin 29) := ps5_0015List.toFinset

theorem tel_rank5_0015 (x : Coord) : sumDist x ps5_0015 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-4 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0015]
  rw [List.sum_toFinset _ (by decide : ps5_0015List.Nodup)]
  norm_num [ps5_0015List]
  <;> ring

theorem rank5_0015 (x : Coord) (h : Valid x) : (741 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 20 + (1 : ℤ) * x 23 + (-4 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0015 (by decide)
  have hc : ps5_0015.card = 38 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0015 x] at hb
  exact hb


end LeapsInBounds.Proofs.Golomb586Case5Direct
