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

def ps_000List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (26, 27), (26, 28), (27, 28)]
def ps_000 : Finset (Fin 29 × Fin 29) := ps_000List.toFinset

theorem tel_rank_000 (x : Coord) : sumDist x ps_000 = (-2 : ℤ) * x 0 + (1 : ℤ) * x 2 + (1 : ℤ) * x 4 + (-2 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps_000]
  rw [List.sum_toFinset _ (by decide : ps_000List.Nodup)]
  norm_num [ps_000List]
  <;> ring

theorem rank_000 (x : Coord) (h : Valid x) : (36 : ℤ) ≤ (-2 : ℤ) * x 0 + (1 : ℤ) * x 2 + (1 : ℤ) * x 4 + (-2 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_000 (by decide)
  have hc : ps_000.card = 8 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_000 x] at hb
  exact hb

def ps_001List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (1, 2), (2, 3), (24, 25), (26, 27), (26, 28), (27, 28)]
def ps_001 : Finset (Fin 29 × Fin 29) := ps_001List.toFinset

theorem tel_rank_001 (x : Coord) : sumDist x ps_001 = (-2 : ℤ) * x 0 + (1 : ℤ) * x 2 + (1 : ℤ) * x 3 + (-1 : ℤ) * x 24 + (1 : ℤ) * x 25 + (-2 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps_001]
  rw [List.sum_toFinset _ (by decide : ps_001List.Nodup)]
  norm_num [ps_001List]
  <;> ring

theorem rank_001 (x : Coord) (h : Valid x) : (36 : ℤ) ≤ (-2 : ℤ) * x 0 + (1 : ℤ) * x 2 + (1 : ℤ) * x 3 + (-1 : ℤ) * x 24 + (1 : ℤ) * x 25 + (-2 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_001 (by decide)
  have hc : ps_001.card = 8 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_001 x] at hb
  exact hb

def ps_002List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (7, 8), (8, 9),
   (25, 26), (25, 27), (26, 27), (26, 28), (27, 28)]
def ps_002 : Finset (Fin 29 × Fin 29) := ps_002List.toFinset

theorem tel_rank_002 (x : Coord) : sumDist x ps_002 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps_002]
  rw [List.sum_toFinset _ (by decide : ps_002List.Nodup)]
  norm_num [ps_002List]
  <;> ring

theorem rank_002 (x : Coord) (h : Valid x) : (91 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 9 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_002 (by decide)
  have hc : ps_002.card = 13 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_002 x] at hb
  exact hb

def ps_003List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (9, 10), (10, 11),
   (25, 26), (25, 27), (26, 27), (26, 28), (27, 28)]
def ps_003 : Finset (Fin 29 × Fin 29) := ps_003List.toFinset

theorem tel_rank_003 (x : Coord) : sumDist x ps_003 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps_003]
  rw [List.sum_toFinset _ (by decide : ps_003List.Nodup)]
  norm_num [ps_003List]
  <;> ring

theorem rank_003 (x : Coord) (h : Valid x) : (91 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-2 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_003 (by decide)
  have hc : ps_003.card = 13 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_003 x] at hb
  exact hb

def ps_004List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (24, 25),
   (25, 26), (25, 27), (26, 27), (26, 28), (27, 28)]
def ps_004 : Finset (Fin 29 × Fin 29) := ps_004List.toFinset

theorem tel_rank_004 (x : Coord) : sumDist x ps_004 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps_004]
  rw [List.sum_toFinset _ (by decide : ps_004List.Nodup)]
  norm_num [ps_004List]
  <;> ring

theorem rank_004 (x : Coord) (h : Valid x) : (91 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 24 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_004 (by decide)
  have hc : ps_004.card = 13 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_004 x] at hb
  exact hb

def ps_005List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (9, 10),
   (10, 11), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_005 : Finset (Fin 29 × Fin 29) := ps_005List.toFinset

theorem tel_rank_005 (x : Coord) : sumDist x ps_005 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_005]
  rw [List.sum_toFinset _ (by decide : ps_005List.Nodup)]
  norm_num [ps_005List]
  <;> ring

theorem rank_005 (x : Coord) (h : Valid x) : (120 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_005 (by decide)
  have hc : ps_005.card = 15 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_005 x] at hb
  exact hb

def ps_006List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (9, 10),
   (17, 18), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_006 : Finset (Fin 29 × Fin 29) := ps_006List.toFinset

theorem tel_rank_006 (x : Coord) : sumDist x ps_006 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_006]
  rw [List.sum_toFinset _ (by decide : ps_006List.Nodup)]
  norm_num [ps_006List]
  <;> ring

theorem rank_006 (x : Coord) (h : Valid x) : (120 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_006 (by decide)
  have hc : ps_006.card = 15 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_006 x] at hb
  exact hb

def ps_007List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (9, 10),
   (10, 11), (17, 18), (25, 26), (25, 27), (25, 28), (26, 27), (26, 28), (27, 28)]
def ps_007 : Finset (Fin 29 × Fin 29) := ps_007List.toFinset

theorem tel_rank_007 (x : Coord) : sumDist x ps_007 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  simp only [sumDist, ps_007]
  rw [List.sum_toFinset _ (by decide : ps_007List.Nodup)]
  norm_num [ps_007List]
  <;> ring

theorem rank_007 (x : Coord) (h : Valid x) : (136 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (2 : ℤ) * x 3 + (1 : ℤ) * x 4 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 11 + (-1 : ℤ) * x 17 + (1 : ℤ) * x 18 + (-3 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (1 : ℤ) * x 27 + (3 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps_007 (by decide)
  have hc : ps_007.card = 16 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank_007 x] at hb
  exact hb

end LeapsInBounds.Proofs.Golomb586Case1Direct
