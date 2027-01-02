module

public import LeapsInBounds.Proofs.BookRamsey719.Full

@[expose] public section

/-!
# The graph on high neighbours with six pages
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o i j : V}

def good (A : Graph) (o : V) :=
  (redNeighbors A o).filter fun i => deg A i = 23 ∧ common A o i = 6

theorem mem_good : i ∈ good A o ↔ A o i = 1 ∧ deg A i = 23 ∧ common A o i = 6 := by
  simp [good]

def count (A : Graph) (o i : V) := contacts A (good A o) i

variable (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (ho : deg A o = 23)
include h mx ho

theorem local_price : 184 ≤ 2*spent A o + 8*near A 23 o + 8*(good A o).card := by
  let U := redNeighbors A o
  have per (i : V) (hi : i ∈ U) : 8 ≤ 2*D A o i + 8*loss A 23 i +
      (if deg A i = 23 ∧ common A o i = 6 then 8 else 0) := by
    have e := mem_redNeighbors.mp hi
    have r := red h e
    have n := dn h o i
    have := mx i
    unfold loss
    by_cases t : deg A i = 23
    · have := full_or_small h mx e ho t
      split <;> omega
    split <;> omega
  have z := sum_le_sum per
  unfold U at z
  rw [sum_const, nsmul_eq_mul, card_redNeighbors h, ho, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, spent_nei h, near_nei h, ← sum_filter, sum_const,nsmul_eq_mul] at z
  unfold good
  linarith!

theorem local_bound :
    5*spent A o + unused A (redNeighbors A o) ≤ 8*(good A o).card-76 := by
  have z := root_strong h mx ho 12
  norm_num [budget] at z
  linarith only [z, local_price h mx ho]

theorem size_min : 10 ≤ (good A o).card := by
  have := local_bound h mx ho
  have := sn h o
  have := unused_nn h (redNeighbors A o)
  omega

theorem high_page (hi : i ∈ good A o) (hj : j ∈ pages A o i) (d : deg A j = 23) :
    j ∈ good A o := by
  obtain ⟨oi,di,qi⟩ := mem_good.mp hi
  exact mem_good.mpr ⟨(mem_redCommon.mp hj).1, d,(saturated h mx oi ho di qi hj).1⟩

omit mx ho in
theorem count_pages (o i : V) :
    count A o i = ∑ j ∈ pages A o i, if j ∈ good A o then (1:ℤ) else 0 := by
  rw [count,contacts,← sum_filter]
  calc
    _ = ∑ j ∈ (good A o).filter (fun j => A i j = 1), (1:ℤ) := by
      rw [sum_filter]
      exact sum_congr rfl fun j _ => by rcases h.binary i j with e|e <;> simp [e]
    _ = _ := by
      congr 1
      ext j
      simp only [mem_filter,pages,mem_redCommon,mem_good]
      tauto

theorem count_range (hi : i ∈ good A o) :
    3 ≤ count A o i ∧ count A o i ≤ 6 ∧ 6 - count A o i ≤ missing A o i 23 := by
  obtain ⟨oi,di,qi⟩ := mem_good.mp hi
  have g (j) (hj : j ∈ pages A o i) :
      1 ≤ (if j ∈ good A o then (1:ℤ) else 0) + loss A 23 j := by
    have := mx j
    unfold loss
    split
    · omega
    next m => have : deg A j ≠ 23 := fun u => m (high_page h mx ho hi hj u); omega
  have z := sum_le_sum g
  have u := sum_le_sum (s:=pages A o i) fun j _ =>
    (show (if j ∈ good A o then (1:ℤ) else 0) ≤ 1 by split <;> norm_num)
  have sc : ((pages A o i).card:ℤ) = 6 := (card_redCommon h o i).trans qi
  rw [sum_const,nsmul_eq_mul,sc,sum_add_distrib,← count_pages h] at z
  rw [sum_const,nsmul_eq_mul,sc,← count_pages h] at u
  have t := full_loss h mx oi ho di qi
  unfold missing at *
  omega

theorem no_triangle (hi : i ∈ good A o) {x y : V} (hx : x ∈ good A o) (hy : y ∈ good A o)
    (ix : A i x = 1) (iy : A i y = 1) : A x y = 0 := by
  obtain ⟨oi,di,qi⟩ := mem_good.mp hi
  exact independent h mx oi ho di qi (mem_redCommon.mpr ⟨(mem_good.mp hx).1, ix⟩)
    (mem_redCommon.mpr ⟨(mem_good.mp hy).1, iy⟩)
end LeapsInBounds.Proofs.BookRamsey719
