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

def ps5_0104List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (23, 25), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0104 : Finset (Fin 29 × Fin 29) := ps5_0104List.toFinset

theorem tel_rank5_0104 (x : Coord) : sumDist x ps5_0104 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0104]
  rw [List.sum_toFinset _ (by decide : ps5_0104List.Nodup)]
  norm_num [ps5_0104List]
  <;> ring

theorem rank5_0104 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 13 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0104 (by decide)
  have hc : ps5_0104.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0104 x] at hb
  exact hb

def ps5_0105List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (23, 25), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0105 : Finset (Fin 29 × Fin 29) := ps5_0105List.toFinset

theorem tel_rank5_0105 (x : Coord) : sumDist x ps5_0105 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 12 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0105]
  rw [List.sum_toFinset _ (by decide : ps5_0105List.Nodup)]
  norm_num [ps5_0105List]
  <;> ring

theorem rank5_0105 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 12 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0105 (by decide)
  have hc : ps5_0105.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0105 x] at hb
  exact hb

def ps5_0106List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13),
   (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19),
   (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (23, 25), (24, 25),
   (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0106 : Finset (Fin 29 × Fin 29) := ps5_0106List.toFinset

theorem tel_rank5_0106 (x : Coord) : sumDist x ps5_0106 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0106]
  rw [List.sum_toFinset _ (by decide : ps5_0106List.Nodup)]
  norm_num [ps5_0106List]
  <;> ring

theorem rank5_0106 (x : Coord) (h : Valid x) : (1653 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0106 (by decide)
  have hc : ps5_0106.card = 57 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0106 x] at hb
  exact hb

def ps5_0107List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18),
   (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (23, 25),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0107 : Finset (Fin 29 × Fin 29) := ps5_0107List.toFinset

theorem tel_rank5_0107 (x : Coord) : sumDist x ps5_0107 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0107]
  rw [List.sum_toFinset _ (by decide : ps5_0107List.Nodup)]
  norm_num [ps5_0107List]
  <;> ring

theorem rank5_0107 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0107 (by decide)
  have hc : ps5_0107.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0107 x] at hb
  exact hb

def ps5_0108List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12),
   (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18),
   (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24), (23, 25),
   (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0108 : Finset (Fin 29 × Fin 29) := ps5_0108List.toFinset

theorem tel_rank5_0108 (x : Coord) : sumDist x ps5_0108 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0108]
  rw [List.sum_toFinset _ (by decide : ps5_0108List.Nodup)]
  norm_num [ps5_0108List]
  <;> ring

theorem rank5_0108 (x : Coord) (h : Valid x) : (1711 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 6 + (-2 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0108 (by decide)
  have hc : ps5_0108.card = 58 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0108 x] at hb
  exact hb

def ps5_0109List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (10, 12),
   (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18),
   (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24),
   (23, 25), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0109 : Finset (Fin 29 × Fin 29) := ps5_0109List.toFinset

theorem tel_rank5_0109 (x : Coord) : sumDist x ps5_0109 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0109]
  rw [List.sum_toFinset _ (by decide : ps5_0109List.Nodup)]
  norm_num [ps5_0109List]
  <;> ring

theorem rank5_0109 (x : Coord) (h : Valid x) : (1770 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 10 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0109 (by decide)
  have hc : ps5_0109.card = 59 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0109 x] at hb
  exact hb

def ps5_0110List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11), (10, 12),
   (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18),
   (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23), (23, 24),
   (23, 25), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0110 : Finset (Fin 29 × Fin 29) := ps5_0110List.toFinset

theorem tel_rank5_0110 (x : Coord) : sumDist x ps5_0110 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 11 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0110]
  rw [List.sum_toFinset _ (by decide : ps5_0110List.Nodup)]
  norm_num [ps5_0110List]
  <;> ring

theorem rank5_0110 (x : Coord) (h : Valid x) : (1770 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 11 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0110 (by decide)
  have hc : ps5_0110.card = 59 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0110 x] at hb
  exact hb

def ps5_0111List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6),
   (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11),
   (10, 12), (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17),
   (16, 18), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (21, 23), (22, 23),
   (23, 24), (23, 25), (24, 25), (24, 26), (24, 27), (24, 28), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps5_0111 : Finset (Fin 29 × Fin 29) := ps5_0111List.toFinset

theorem tel_rank5_0111 (x : Coord) : sumDist x ps5_0111 = (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0111]
  rw [List.sum_toFinset _ (by decide : ps5_0111List.Nodup)]
  norm_num [ps5_0111List]
  <;> ring

theorem rank5_0111 (x : Coord) (h : Valid x) : (1830 : ℤ) ≤ (-4 : ℤ) * x 0 + (-2 : ℤ) * x 1 + (2 : ℤ) * x 3 + (3 : ℤ) * x 4 + (-1 : ℤ) * x 5 + (-1 : ℤ) * x 6 + (-1 : ℤ) * x 7 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 10 + (1 : ℤ) * x 11 + (1 : ℤ) * x 22 + (-3 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (2 : ℤ) * x 27 + (4 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0111 (by decide)
  have hc : ps5_0111.card = 60 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0111 x] at hb
  exact hb


end LeapsInBounds.Proofs.Golomb586Case5Direct
