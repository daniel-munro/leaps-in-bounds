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

def ps5_0000List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (7, 8), (25, 26), (26, 27), (26, 28), (27, 28)]
def ps5_0000 : Finset (Fin 29 × Fin 29) := ps5_0000List.toFinset

theorem tel_rank5_0000 (x : Coord) : sumDist x ps5_0000 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0000]
  rw [List.sum_toFinset _ (by decide : ps5_0000List.Nodup)]
  norm_num [ps5_0000List]
  <;> ring

theorem rank5_0000 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 7 + (1 : ℤ) * x 8 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0000 (by decide)
  have hc : ps5_0000.card = 11 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0000 x] at hb
  exact hb

def ps5_0001List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (8, 9), (25, 26), (26, 27), (26, 28), (27, 28)]
def ps5_0001 : Finset (Fin 29 × Fin 29) := ps5_0001List.toFinset

theorem tel_rank5_0001 (x : Coord) : sumDist x ps5_0001 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0001]
  rw [List.sum_toFinset _ (by decide : ps5_0001List.Nodup)]
  norm_num [ps5_0001List]
  <;> ring

theorem rank5_0001 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 8 + (1 : ℤ) * x 9 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0001 (by decide)
  have hc : ps5_0001.card = 11 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0001 x] at hb
  exact hb

def ps5_0002List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (9, 10), (25, 26), (26, 27), (26, 28), (27, 28)]
def ps5_0002 : Finset (Fin 29 × Fin 29) := ps5_0002List.toFinset

theorem tel_rank5_0002 (x : Coord) : sumDist x ps5_0002 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0002]
  rw [List.sum_toFinset _ (by decide : ps5_0002List.Nodup)]
  norm_num [ps5_0002List]
  <;> ring

theorem rank5_0002 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 9 + (1 : ℤ) * x 10 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0002 (by decide)
  have hc : ps5_0002.card = 11 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0002 x] at hb
  exact hb

def ps5_0003List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (11, 12), (25, 26), (26, 27), (26, 28), (27, 28)]
def ps5_0003 : Finset (Fin 29 × Fin 29) := ps5_0003List.toFinset

theorem tel_rank5_0003 (x : Coord) : sumDist x ps5_0003 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 11 + (1 : ℤ) * x 12 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0003]
  rw [List.sum_toFinset _ (by decide : ps5_0003List.Nodup)]
  norm_num [ps5_0003List]
  <;> ring

theorem rank5_0003 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 11 + (1 : ℤ) * x 12 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0003 (by decide)
  have hc : ps5_0003.card = 11 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0003 x] at hb
  exact hb

def ps5_0004List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (18, 19), (25, 26), (26, 27), (26, 28), (27, 28)]
def ps5_0004 : Finset (Fin 29 × Fin 29) := ps5_0004List.toFinset

theorem tel_rank5_0004 (x : Coord) : sumDist x ps5_0004 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0004]
  rw [List.sum_toFinset _ (by decide : ps5_0004List.Nodup)]
  norm_num [ps5_0004List]
  <;> ring

theorem rank5_0004 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 18 + (1 : ℤ) * x 19 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0004 (by decide)
  have hc : ps5_0004.card = 11 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0004 x] at hb
  exact hb

def ps5_0005List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (19, 20), (25, 26), (26, 27), (26, 28), (27, 28)]
def ps5_0005 : Finset (Fin 29 × Fin 29) := ps5_0005List.toFinset

theorem tel_rank5_0005 (x : Coord) : sumDist x ps5_0005 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 20 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0005]
  rw [List.sum_toFinset _ (by decide : ps5_0005List.Nodup)]
  norm_num [ps5_0005List]
  <;> ring

theorem rank5_0005 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 19 + (1 : ℤ) * x 20 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0005 (by decide)
  have hc : ps5_0005.card = 11 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0005 x] at hb
  exact hb

def ps5_0006List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (20, 21), (25, 26), (26, 27), (26, 28), (27, 28)]
def ps5_0006 : Finset (Fin 29 × Fin 29) := ps5_0006List.toFinset

theorem tel_rank5_0006 (x : Coord) : sumDist x ps5_0006 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0006]
  rw [List.sum_toFinset _ (by decide : ps5_0006List.Nodup)]
  norm_num [ps5_0006List]
  <;> ring

theorem rank5_0006 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 20 + (1 : ℤ) * x 21 + (-1 : ℤ) * x 25 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0006 (by decide)
  have hc : ps5_0006.card = 11 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0006 x] at hb
  exact hb

def ps5_0007List : List (Fin 29 × Fin 29) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (24, 25), (25, 26), (26, 27), (26, 28), (27, 28)]
def ps5_0007 : Finset (Fin 29 × Fin 29) := ps5_0007List.toFinset

theorem tel_rank5_0007 (x : Coord) : sumDist x ps5_0007 = (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 24 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  simp only [sumDist, ps5_0007]
  rw [List.sum_toFinset _ (by decide : ps5_0007List.Nodup)]
  norm_num [ps5_0007List]
  <;> ring

theorem rank5_0007 (x : Coord) (h : Valid x) : (66 : ℤ) ≤ (-3 : ℤ) * x 0 + (-1 : ℤ) * x 1 + (1 : ℤ) * x 2 + (3 : ℤ) * x 3 + (-1 : ℤ) * x 24 + (-1 : ℤ) * x 26 + (2 : ℤ) * x 28 := by
  have hb := rank_sum_lower x h ps5_0007 (by decide)
  have hc : ps5_0007.card = 11 := by decide
  rw [hc] at hb
  norm_num [Finset.sum_range_succ] at hb
  rw [tel_rank5_0007 x] at hb
  exact hb


end LeapsInBounds.Proofs.Golomb586Case5Direct
