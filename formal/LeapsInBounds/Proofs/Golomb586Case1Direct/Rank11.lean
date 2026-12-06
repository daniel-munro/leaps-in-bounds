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

def ps_088List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (7, 9), (8, 9), (9, 10), (10, 11), (11, 12),
   (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (17, 19), (18, 19),
   (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27),
   (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_088 : Finset (Fin 29 × Fin 29) := ps_088List.toFinset

theorem tel_rank_088 (x : Coord) : sumDist x ps_088 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 19 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_088]
  rw [List.sum_toFinset _ (by decide : ps_088List.Nodup)]
  norm_num [ps_088List]
  <;> ring

theorem rank_088 (x : Coord) (h : Valid x) : (780 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 19 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_088 (by decide)
  have hc : ps_088.card = 39 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_088 x] at hb
  exact hb

def ps_089List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8),
   (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16),
   (15, 17), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21),
   (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_089 : Finset (Fin 29 × Fin 29) := ps_089List.toFinset

theorem tel_rank_089 (x : Coord) : sumDist x ps_089 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_089]
  rw [List.sum_toFinset _ (by decide : ps_089List.Nodup)]
  norm_num [ps_089List]
  <;> ring

theorem rank_089 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 16 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_089 (by decide)
  have hc : ps_089.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_089 x] at hb
  exact hb

def ps_090List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (6, 8), (7, 8), (7, 9),
   (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17),
   (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21),
   (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_090 : Finset (Fin 29 × Fin 29) := ps_090List.toFinset

theorem tel_rank_090 (x : Coord) : sumDist x ps_090 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (2 : ℤ) * x 10 + (-1 : ℤ) * x 12 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_090]
  rw [List.sum_toFinset _ (by decide : ps_090List.Nodup)]
  norm_num [ps_090List]
  <;> ring

theorem rank_090 (x : Coord) (h : Valid x) : (1596 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (2 : ℤ) * x 10 + (-1 : ℤ) * x 12 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_090 (by decide)
  have hc : ps_090.card = 56 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_090 x] at hb
  exact hb

def ps_091List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8),
   (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16),
   (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20),
   (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_091 : Finset (Fin 29 × Fin 29) := ps_091List.toFinset

theorem tel_rank_091 (x : Coord) : sumDist x ps_091 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (2 : ℤ) * x 10 + (-1 : ℤ) * x 12 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_091]
  rw [List.sum_toFinset _ (by decide : ps_091List.Nodup)]
  norm_num [ps_091List]
  <;> ring

theorem rank_091 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (2 : ℤ) * x 10 + (-1 : ℤ) * x 12 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_091 (by decide)
  have hc : ps_091.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_091 x] at hb
  exact hb

def ps_092List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8),
   (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16),
   (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20),
   (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_092 : Finset (Fin 29 × Fin 29) := ps_092List.toFinset

theorem tel_rank_092 (x : Coord) : sumDist x ps_092 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_092]
  rw [List.sum_toFinset _ (by decide : ps_092List.Nodup)]
  norm_num [ps_092List]
  <;> ring

theorem rank_092 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_092 (by decide)
  have hc : ps_092.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_092 x] at hb
  exact hb

def ps_093List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (6, 8), (7, 8), (7, 9),
   (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16),
   (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20),
   (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_093 : Finset (Fin 29 × Fin 29) := ps_093List.toFinset

theorem tel_rank_093 (x : Coord) : sumDist x ps_093 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_093]
  rw [List.sum_toFinset _ (by decide : ps_093List.Nodup)]
  norm_num [ps_093List]
  <;> ring

theorem rank_093 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_093 (by decide)
  have hc : ps_093.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_093 x] at hb
  exact hb

def ps_094List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8),
   (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12),
   (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16),
   (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20),
   (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_094 : Finset (Fin 29 × Fin 29) := ps_094List.toFinset

theorem tel_rank_094 (x : Coord) : sumDist x ps_094 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_094]
  rw [List.sum_toFinset _ (by decide : ps_094List.Nodup)]
  norm_num [ps_094List]
  <;> ring

theorem rank_094 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_094 (by decide)
  have hc : ps_094.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_094 x] at hb
  exact hb

def ps_095List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8),
   (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16),
   (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20), (18, 21),
   (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_095 : Finset (Fin 29 × Fin 29) := ps_095List.toFinset

theorem tel_rank_095 (x : Coord) : sumDist x ps_095 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_095]
  rw [List.sum_toFinset _ (by decide : ps_095List.Nodup)]
  norm_num [ps_095List]
  <;> ring

theorem rank_095 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 21 + (1 : ℤ) * x 22 + (1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_095 (by decide)
  have hc : ps_095.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_095 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
