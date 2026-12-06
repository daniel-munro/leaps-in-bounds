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

def ps_080List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13),
   (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21),
   (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (25, 26), (25, 27),
   (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_080 : Finset (Fin 29 × Fin 29) := ps_080List.toFinset

theorem tel_rank_080 (x : Coord) : sumDist x ps_080 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-2 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_080]
  rw [List.sum_toFinset _ (by decide : ps_080List.Nodup)]
  norm_num [ps_080List]
  <;> ring

theorem rank_080 (x : Coord) (h : Valid x) : (666 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-2 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_080 (by decide)
  have hc : ps_080.card = 36 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_080 x] at hb
  exact hb

def ps_081List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
   (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18),
   (18, 19), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26),
   (24, 27), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_081 : Finset (Fin 29 × Fin 29) := ps_081List.toFinset

theorem tel_rank_081 (x : Coord) : sumDist x ps_081 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-2 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_081]
  rw [List.sum_toFinset _ (by decide : ps_081List.Nodup)]
  norm_num [ps_081List]
  <;> ring

theorem rank_081 (x : Coord) (h : Valid x) : (780 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-2 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_081 (by decide)
  have hc : ps_081.card = 39 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_081 x] at hb
  exact hb

def ps_082List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15),
   (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (23, 24), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28),
   (27, 28)]
def ps_082 : Finset (Fin 29 × Fin 29) := ps_082List.toFinset

theorem tel_rank_082 (x : Coord) : sumDist x ps_082 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_082]
  rw [List.sum_toFinset _ (by decide : ps_082List.Nodup)]
  norm_num [ps_082List]
  <;> ring

theorem rank_082 (x : Coord) (h : Valid x) : (561 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_082 (by decide)
  have hc : ps_082.card = 33 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_082 x] at hb
  exact hb

def ps_083List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15),
   (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22), (23, 24),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27),
   (26, 28), (27, 28)]
def ps_083 : Finset (Fin 29 × Fin 29) := ps_083List.toFinset

theorem tel_rank_083 (x : Coord) : sumDist x ps_083 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_083]
  rw [List.sum_toFinset _ (by decide : ps_083List.Nodup)]
  norm_num [ps_083List]
  <;> ring

theorem rank_083 (x : Coord) (h : Valid x) : (595 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 5 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-1 : ℤ) * x 23 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_083 (by decide)
  have hc : ps_083.card = 34 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_083 x] at hb
  exact hb

def ps_084List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14),
   (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22),
   (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27),
   (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_084 : Finset (Fin 29 × Fin 29) := ps_084List.toFinset

theorem tel_rank_084 (x : Coord) : sumDist x ps_084 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_084]
  rw [List.sum_toFinset _ (by decide : ps_084List.Nodup)]
  norm_num [ps_084List]
  <;> ring

theorem rank_084 (x : Coord) (h : Valid x) : (666 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_084 (by decide)
  have hc : ps_084.card = 36 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_084 x] at hb
  exact hb

def ps_085List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13),
   (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21),
   (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_085 : Finset (Fin 29 × Fin 29) := ps_085List.toFinset

theorem tel_rank_085 (x : Coord) : sumDist x ps_085 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_085]
  rw [List.sum_toFinset _ (by decide : ps_085List.Nodup)]
  norm_num [ps_085List]
  <;> ring

theorem rank_085 (x : Coord) (h : Valid x) : (703 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_085 (by decide)
  have hc : ps_085.card = 37 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_085 x] at hb
  exact hb

def ps_086List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (5, 6),
   (6, 7), (7, 8), (7, 9), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13),
   (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21),
   (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26),
   (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_086 : Finset (Fin 29 × Fin 29) := ps_086List.toFinset

theorem tel_rank_086 (x : Coord) : sumDist x ps_086 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_086]
  rw [List.sum_toFinset _ (by decide : ps_086List.Nodup)]
  norm_num [ps_086List]
  <;> ring

theorem rank_086 (x : Coord) (h : Valid x) : (703 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 4 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_086 (by decide)
  have hc : ps_086.card = 37 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_086 x] at hb
  exact hb

def ps_087List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (7, 9), (8, 9), (9, 10), (10, 11), (11, 12),
   (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20),
   (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (24, 26), (24, 27), (24, 28),
   (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_087 : Finset (Fin 29 × Fin 29) := ps_087List.toFinset

theorem tel_rank_087 (x : Coord) : sumDist x ps_087 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps_087]
  rw [List.sum_toFinset _ (by decide : ps_087List.Nodup)]
  norm_num [ps_087List]
  <;> ring

theorem rank_087 (x : Coord) (h : Valid x) : (741 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-3 : ℤ) * x 24 + (-2 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_087 (by decide)
  have hc : ps_087.card = 38 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_087 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
