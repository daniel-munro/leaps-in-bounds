module

public import LeapsInBounds.Proofs.BookRamsey418.Counts

@[expose] public section

/-!
# A maximum-degree vertex outside every red four-clique
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}

theorem three_le (C : Finset V) (f : V → ℤ) (nn : ∀ i ∈ C, 0 ≤ f i)
    {x y z : V} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    f x + f y + f z ≤ ∑ i ∈ C, f i := by
  have sub : ({x,y,z} : Finset V) ⊆ C := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with e|e|e <;> rw [e] <;> assumption
  have t := sum_le_sum_of_subset_of_nonneg sub (f:=f) (fun i hi _ => nn i hi)
  simpa [xy,xz,yz,add_assoc] using t


variable (h : Avoiding 3 17 A)
include h

theorem heavy_cap (i : V) (g : 2 ≤ gap A i) :
    sumNbr A (high A) i ≤ cap (mass A) (ct A 3) (ct A 4) (gap A i) := by
  have su : 0 ≤ sumNbr A (gap A) i :=
    sum_nonneg fun j _ => mul_nonneg (by have := h.binary i j; omega) (small_gap h j).1
  have t3 (j : V) : A i j * gap A j + 3*(A i j * high A j) ≤ 3*A i j + nt A 4 j := by
    obtain ⟨lo,hi⟩ := small_gap h j
    unfold high nt
    rcases h.binary i j with b|b <;> rw [b] <;> interval_cases gap A j <;> norm_num
  have t2 (j : V) : A i j * gap A j + 2*(A i j * high A j) +
      (if i=j then gap A i - 2 else 0) ≤ 2*A i j + nt A 3 j + 2*nt A 4 j := by
    obtain ⟨lo,hi⟩ := small_gap h j
    by_cases eq : i = j
    · subst j
      rw [h.loopless]
      unfold nt
      interval_cases gap A i <;> norm_num
    rw [ite_eq_right eq]
    unfold high nt
    rcases h.binary i j with b|b <;> rw [b] <;> interval_cases gap A j <;> norm_num
  have p := sum_le_sum (s:=univ) fun j _ => t3 j
  have q := sum_le_sum (s:=univ) fun j _ => t2 j
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,ite_eq_left (mem_univ _)] at p q
  change sumNbr A (gap A) i + 3*sumNbr A (high A) i ≤ 3*deg A i + ct A 4 at p
  change sumNbr A (gap A) i + 2*sumNbr A (high A) i + (gap A i-2) ≤
    2*deg A i + ct A 3 + 2*ct A 4 at q
  have e : sumNbr A (high A) i ≤ deg A i := by
    refine sum_le_sum (s:=univ) fun j _ => ?_
    unfold high
    rcases h.binary i j with b|b <;> rw [b] <;> split_ifs <;> norm_num
  have z := row_deficit_nonnegative h i
  rw [row_16,sq] at z
  have di : deg A i = 16 - gap A i := by unfold gap; omega
  unfold cap
  dsimp only
  omega

theorem clique_need {i : V} (ng : ¬clear A i) (iv : deg A i = 16) : 4 ≤ sumNbr A (E A) i := by
  unfold clear clearAt at ng
  push Not at ng
  obtain ⟨x,ix,y,hy,z,hz,d⟩ := ng
  obtain ⟨iy,xy⟩ := mem_redCommon.mp hy
  obtain ⟨iz,xz⟩ := mem_redCommon.mp hz
  have yz := (h.binary _ _).resolve_left d
  have k := BookRamseyRow4.k4_sum h ix iy iz xy xz yz
  norm_num at k
  have lb (j : V) : gap A j - 1 ≤ E A j := le_max_left _ _
  have ge : 7 ≤ gap A x + gap A y + gap A z := by unfold gap; omega
  have u := three_le (redNeighbors A i) (E A) (fun _ _ => le_max_right _ _)
    (mem_redNeighbors.mpr ix) (mem_redNeighbors.mpr iy) (mem_redNeighbors.mpr iz)
    (red_ne h xy) (red_ne h xz) (red_ne h yz)
  have eq : sumNbr A (E A) i = ∑ j ∈ redNeighbors A i, E A j := by
    unfold sumNbr redNeighbors; rw [sum_filter]
    apply sum_congr rfl; intro j _
    rcases h.binary i j with a|a <;> simp [a]
  linarith only [lb x, lb y, lb z, ge, u, eq]

theorem clean_root : ∃ o, deg A o = 16 ∧ clear A o := by
  by_contra! none
  have lb (i : V) : 4*high A i ≤ high A i * sumNbr A (E A) i := by
    unfold high; split_ifs with hi
    · have i0 : deg A i = 16 := by unfold gap at hi; omega
      simpa using clique_need h (none i i0) i0
    · simp
  let L := cap (mass A) (ct A 3) (ct A 4)
  have ub (i : V) : sumNbr A (high A) i * E A i ≤
      L 2 * nt A 2 i + 2 * L 3 * nt A 3 i + 3 * L 4 * nt A 4 i := by
    obtain ⟨lo,hi⟩ := small_gap h i
    have u : 2 ≤ gap A i → sumNbr A (high A) i ≤ L (gap A i) := heavy_cap h i
    unfold nt E
    interval_cases gap A i <;> norm_num at * <;> omega
  have e : (∑ i, high A i * sumNbr A (E A) i) = ∑ i, sumNbr A (high A) i * E A i := by
    unfold sumNbr
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]; ring
  have a := sum_le_sum (s:=univ) fun i _ => lb i
  have b := sum_le_sum (s:=univ) fun i _ => ub i
  rw [← mul_sum,e] at a
  simp only [sum_add_distrib,← mul_sum] at b
  obtain ⟨r,s,t⟩ := totals h
  have p := limited (mass_le h) (ct_nonneg A 2) (ct_nonneg A 3) (ct_nonneg A 4) s t
  have c := a.trans b
  change 4 * (∑ i, high A i) ≤ L 2 * ct A 2 + 2 * L 3 * ct A 3 + 3 * L 4 * ct A 4 at c
  rw [r] at c
  unfold L at c
  linarith only [p,c]

end LeapsInBounds.Proofs.BookRamsey418
