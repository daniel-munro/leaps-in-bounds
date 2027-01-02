module

public import LeapsInBounds.Proofs.BookRamsey518.Loss

@[expose] public section

/-!
# Selecting a root with no local triangle
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


variable (h : Avoiding 4 17 A) (bd : ∀ i, deg A i ≤ 18)
include h bd

theorem heavy_cap (i : V) (g : 2 ≤ gap A i) :
    sumNbr A (high A) i ≤ if mass A < 16 then 16 else 12 := by
  have pt (j : V) : A i j * gap A j + 3*(A i j * high A j) ≤ 3*A i j := by
    have hn := (small_gap h bd j).1
    have hh := (small_gap h bd j).2
    unfold high
    rcases h.binary i j with b|b <;> rw [b] <;> split_ifs <;> linarith
  have t := sum_le_sum (s:=univ) fun j _ => pt j
  rw [sum_add_distrib,← mul_sum,← mul_sum,show (∑ j, A i j) = deg A i from rfl] at t
  change sumNbr A (gap A) i + 3 * sumNbr A (high A) i ≤ 3*deg A i at t
  have d : deg A i ≤ 16 := by unfold gap at g; omega
  have b : 0 ≤ sumNbr A (gap A) i :=
    sum_nonneg fun j _ => mul_nonneg (by have := h.binary i j; omega) (small_gap h bd j).1
  split_ifs with e
  · linarith
  · have k : 4 ≤ gap A i ^ 2 := by nlinarith
    have u := row_deficit_nonnegative h i
    rw [row_18] at u
    omega

omit bd in
theorem need {i : V} (ng : ¬clear A i) (iv : deg A i = 18) : 3 ≤ sumNbr A (E A) i := by
  unfold clear clearAt at ng
  push Not at ng
  obtain ⟨x,ix,y,hy,z,hz,d⟩ := ng
  obtain ⟨iy,xy⟩ := mem_redCommon.mp hy
  obtain ⟨iz,xz⟩ := mem_redCommon.mp hz
  have yz := (h.binary _ _).resolve_left d
  have k := BookRamsey520.k4_sum h ix iy iz xy xz yz
  norm_num at k
  have lb (j : V) : gap A j - 1 ≤ E A j := le_max_left _ _
  have ge : 6 ≤ gap A x + gap A y + gap A z := by unfold gap; omega
  have u := three_le (redNeighbors A i) (E A) (fun _ _ => le_max_right _ _)
    (mem_redNeighbors.mpr ix) (mem_redNeighbors.mpr iy) (mem_redNeighbors.mpr iz)
    (red_ne h xy) (red_ne h xz) (red_ne h yz)
  have eq : sumNbr A (E A) i = ∑ j ∈ redNeighbors A i, E A j := by
    unfold sumNbr redNeighbors; rw [sum_filter]
    apply sum_congr rfl; intro j _
    rcases h.binary i j with a|a <;> simp [a]
  linarith only [lb x, lb y, lb z, ge, u, eq]

theorem clean_root : ∃ o, deg A o = 18 ∧ clear A o := by
  by_contra! none
  let m := if mass A < 16 then (16:ℤ) else 12
  have lb (i : V) : 3*high A i ≤ high A i * sumNbr A (E A) i := by
    unfold high; split_ifs with hi
    · have i0 : deg A i = 18 := by unfold gap at hi; omega
      simpa using need h (none i i0) i0
    · simp
  have ub (i : V) : sumNbr A (high A) i * E A i ≤ m * E A i := by
    by_cases g : 2 ≤ gap A i
    · exact mul_le_mul_of_nonneg_right (heavy_cap h bd i g) (le_max_right _ _)
    · have t : E A i = 0 := max_eq_right (by omega)
      rw [t,mul_zero,mul_zero]
  have e : (∑ i, high A i * sumNbr A (E A) i) = ∑ i, sumNbr A (high A) i * E A i := by
    unfold sumNbr
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]; ring
  have a := sum_le_sum (s:=univ) fun i _ => lb i
  have b := sum_le_sum (s:=univ) fun i _ => ub i
  rw [← mul_sum,e] at a
  rw [← mul_sum] at b
  have c := a.trans b
  obtain ⟨r,s,t,u,v⟩ := total_ineq h bd
  obtain ⟨p,k⟩ := mass_even h
  unfold m at c
  by_cases l : mass A < 18
  · have n := v l
    split_ifs at c <;> omega
  · have m18 : 18 ≤ mass A := by omega
    rw [ite_eq_right (show ¬ mass A < 16 by omega)] at c
    by_cases v18 : mass A = 18
    · have z0 : 10 ≤ ∑ i, E A i := by omega
      omega
    · have v20 : 20 ≤ mass A := by omega
      omega

end LeapsInBounds.Proofs.BookRamsey518
