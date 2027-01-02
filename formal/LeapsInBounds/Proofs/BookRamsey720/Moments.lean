module

public import LeapsInBounds.Proofs.BookRamsey720.LowCount

@[expose] public section

/-!
# Moments of low-neighbour counts
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

variable (h : Avoiding 6 19 A)
include h

theorem low_square : ∑ i, near A 23 i * near A 23 i =
    ∑ j ∈ low A, ∑ i, A j i * near A 23 i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul]
  have z : ∑ j ∈ low A, A j i = near A 23 i :=
    (sum_congr rfl (fun j _ => h.symm j i)).trans (low_count h i)
  rw [z]

theorem diag_common (j : V) : common A j j = deg A j := by
  unfold common deg
  exact sum_congr rfl fun i _ => by rw [h.symm i j, BookRamseyRow4.A_sq h]

theorem small_common (ne : i ≠ j) : common A i j ≤ 12 := by
  rcases h.binary i j with e|e
  · rw [blue ne e]
    have := cap h i
    have := cap h j
    have := dn h i j
    omega
  linarith only [h.red_cap i j e]

theorem near_dot (j : V) : ∑ i, A j i * near A 23 i = ∑ x ∈ low A, common A j x := by
  simp_rw [← low_contacts h]
  exact contacts_dot _ A j

theorem near_full (lj : deg A j = 22) (cj : near A 23 j = mass A 23 - 1) :
    ∑ i, A j i * near A 23 i = 6*mass A 23 + 16 - ∑ x ∈ low A, D A j x := by
  rw [near_dot h]
  have p (x : V) (hx : x ∈ low A) :
      common A j x = 6 + (if j=x then 16 else 0) - D A j x := by
    by_cases e : j = x
    · subst x; rw [diag_common h, lj, dd h]; norm_num
    rw [ite_eq_right e, add_zero, red h (all_other h lj cj (mem_low.mp hx) e)]
  rw [sum_congr rfl p, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    low_card h, sum_ite_eq, ite_eq_left (mem_low.mpr lj)]
  ring

theorem lowD_le (i : V) : (∑ x ∈ low A, D A i x) ≤ row A i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => dn h i x)

omit h in
theorem lowD_zero (j : V) (z : ∀ x, deg A x = 22 → D A j x = 0) :
    ∑ x ∈ low A, D A j x = 0 := sum_eq_zero fun x hx => z x (mem_low.mp hx)

theorem contact_every (i : V) (c : near A 23 i = mass A 23) (lj : deg A j = 22) :
    A i j = 1 := by
  have z : ∑ x ∈ low A, (1-A i x) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, low_card h, low_count h, c]
    ring
  have e := sum_eq_of_nonneg _ (fun x _ => sub_nonneg.mpr (bit h i x)) z (mem_low.mpr lj)
  omega

theorem exact_walk (b : D A j i = row A j) (x : V) :
    walk A j x = A x i * D A j i := by
  have z (y : V) (_ : y ∈ univ) (ne : y ≠ i) : A x y * D A j y = 0 := by
    have p := sum_pair (f:=D A j) (fun y _ => dn h j y) (mem_univ i) (mem_univ y) ne.symm
    change D A j i + D A j y ≤ row A j at p
    have := dn h j y
    rw [show D A j y = 0 from by omega, mul_zero]
  rw [walk, sum_eq_single i z (by simp)]

omit h in
theorem two_units {f : V → ℤ} (nn : ∀ i, 0 ≤ f i) (two : ∑ i, f i = 2) :
    (∃ x, f x = 2) ∨ ∃ x y, x ≠ y ∧ f x = 1 ∧ f y = 1 := by
  by_cases u : ∃ x, f x = 2
  · exact Or.inl u
  push Not at u
  have p (x : V) : f x = 0 ∨ f x = 1 := by
    have b := single_le_sum (f:=f) (fun y _ => nn y) (mem_univ x)
    have := nn x
    have := u x
    omega
  have eq : ∑ x, f x = ∑ x, (if f x = 1 then (1:ℤ) else 0) := by
    refine sum_congr rfl fun x _ => ?_
    rcases p x with e|e <;> simp [e]
  rw [eq, sum_boole] at two
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp
    (show 1 < (univ.filter fun x => f x = 1).card from by omega)
  exact Or.inr ⟨x,y,ne,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩

end LeapsInBounds.Proofs.BookRamsey720
