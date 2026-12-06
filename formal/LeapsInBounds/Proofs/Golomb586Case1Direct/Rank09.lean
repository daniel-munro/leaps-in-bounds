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

def ps_072List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (7, 9), (8, 9), (9, 10), (10, 11), (11, 12),
   (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20),
   (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (25, 27), (25, 28),
   (26, 27), (26, 28), (27, 28)]
def ps_072 : Finset (Fin 29 × Fin 29) := ps_072List.toFinset

theorem tel_rank_072 (x : Coord) : sumDist x ps_072 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_072]
  rw [List.sum_toFinset _ (by decide : ps_072List.Nodup)]
  norm_num [ps_072List]
  <;> ring

theorem rank_072 (x : Coord) (h : Valid x) : (630 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_072 (by decide)
  have hc : ps_072.card = 35 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_072 x] at hb
  exact hb

def ps_073List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (7, 9), (8, 9),
   (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17),
   (17, 18), (18, 19), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_073 : Finset (Fin 29 × Fin 29) := ps_073List.toFinset

theorem tel_rank_073 (x : Coord) : sumDist x ps_073 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_073]
  rw [List.sum_toFinset _ (by decide : ps_073List.Nodup)]
  norm_num [ps_073List]
  <;> ring

theorem rank_073 (x : Coord) (h : Valid x) : (741 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_073 (by decide)
  have hc : ps_073.card = 38 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_073 x] at hb
  exact hb

def ps_074List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15),
   (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (23, 24), (24, 25),
   (24, 26), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_074 : Finset (Fin 29 × Fin 29) := ps_074List.toFinset

theorem tel_rank_074 (x : Coord) : sumDist x ps_074 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_074]
  rw [List.sum_toFinset _ (by decide : ps_074List.Nodup)]
  norm_num [ps_074List]
  <;> ring

theorem rank_074 (x : Coord) (h : Valid x) : (496 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_074 (by decide)
  have hc : ps_074.card = 31 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_074 x] at hb
  exact hb

def ps_075List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15),
   (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22), (23, 24),
   (24, 25), (24, 26), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_075 : Finset (Fin 29 × Fin 29) := ps_075List.toFinset

theorem tel_rank_075 (x : Coord) : sumDist x ps_075 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_075]
  rw [List.sum_toFinset _ (by decide : ps_075List.Nodup)]
  norm_num [ps_075List]
  <;> ring

theorem rank_075 (x : Coord) (h : Valid x) : (528 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_075 (by decide)
  have hc : ps_075.card = 32 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_075 x] at hb
  exact hb

def ps_076List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14),
   (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (24, 25), (24, 26), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_076 : Finset (Fin 29 × Fin 29) := ps_076List.toFinset

theorem tel_rank_076 (x : Coord) : sumDist x ps_076 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_076]
  rw [List.sum_toFinset _ (by decide : ps_076List.Nodup)]
  norm_num [ps_076List]
  <;> ring

theorem rank_076 (x : Coord) (h : Valid x) : (595 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_076 (by decide)
  have hc : ps_076.card = 34 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_076 x] at hb
  exact hb

def ps_077List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13),
   (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21),
   (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (25, 26), (25, 27), (25, 28),
   (26, 27), (26, 28), (27, 28)]
def ps_077 : Finset (Fin 29 × Fin 29) := ps_077List.toFinset

theorem tel_rank_077 (x : Coord) : sumDist x ps_077 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_077]
  rw [List.sum_toFinset _ (by decide : ps_077List.Nodup)]
  norm_num [ps_077List]
  <;> ring

theorem rank_077 (x : Coord) (h : Valid x) : (630 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_077 (by decide)
  have hc : ps_077.card = 35 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_077 x] at hb
  exact hb

def ps_078List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15),
   (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22), (23, 24),
   (24, 25), (24, 26), (24, 27), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_078 : Finset (Fin 29 × Fin 29) := ps_078List.toFinset

theorem tel_rank_078 (x : Coord) : sumDist x ps_078 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_078]
  rw [List.sum_toFinset _ (by decide : ps_078List.Nodup)]
  norm_num [ps_078List]
  <;> ring

theorem rank_078 (x : Coord) (h : Valid x) : (561 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-2 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_078 (by decide)
  have hc : ps_078.card = 33 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_078 x] at hb
  exact hb

def ps_079List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14),
   (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (25, 26), (25, 27), (25, 28),
   (26, 27), (26, 28), (27, 28)]
def ps_079 : Finset (Fin 29 × Fin 29) := ps_079List.toFinset

theorem tel_rank_079 (x : Coord) : sumDist x ps_079 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-2 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_079]
  rw [List.sum_toFinset _ (by decide : ps_079List.Nodup)]
  norm_num [ps_079List]
  <;> ring

theorem rank_079 (x : Coord) (h : Valid x) : (630 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-2 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_079 (by decide)
  have hc : ps_079.card = 35 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_079 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
