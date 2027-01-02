module

public import LeapsInBounds.Proofs.BookRamsey719.Basic

@[expose] public section

/-!
# Counting two-step walks with both ends in a specified set
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph}

theorem contacts_sum (s : Finset V) (h : Avoiding 6 18 A) :
    ∑ i, contacts A s i = ∑ x ∈ s, deg A x := by
  unfold contacts deg
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => h.symm i x

theorem contacts_dot (s : Finset V) (A : Graph) (v : V) :
    ∑ i, A v i * contacts A s i = ∑ x ∈ s, common A v x := by
  simp only [contacts, mul_sum, common]
  rw [sum_comm]

theorem contacts_trans (s : Finset V) (h : Avoiding 6 18 A) (f : V → ℤ) :
    ∑ x ∈ s, ∑ y ∈ s, A x y * f y = ∑ y ∈ s, contacts A s y * f y := by
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [contacts, sum_mul]
  exact sum_congr rfl fun x _ => by rw [h.symm x y]

/-- The total number of ordered two-step walks with distinct endpoints in s. -/
theorem second (s : Finset V) (h : Avoiding 6 18 A) :
    ∑ i, contacts A s i * (contacts A s i - 1) =
      (∑ x ∈ s, ∑ y ∈ s, common A x y) - ∑ x ∈ s, deg A x := by
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, contacts_sum s h]
  congr 1
  calc
    _ = ∑ i, ∑ x ∈ s, A x i * contacts A s i := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul]
      congr 1
      exact sum_congr rfl fun x _ => h.symm i x
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun x _ => contacts_dot s A x

def unused (A : Graph) (s : Finset V) := ∑ i ∈ s, ∑ j ∈ s, D A i j

theorem unused_nn (h : Avoiding 6 18 A) (s : Finset V) : 0 ≤ unused A s :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => dn h i j

theorem second_bound (s : Finset V) (h : Avoiding 6 18 A) :
    (∑ i, contacts A s i * (contacts A s i - 1)) + unused A s ≤
      ∑ x ∈ s, ((2*deg A x-33)*(s.card-1:ℤ) + (39-2*deg A x)*contacts A s x) := by
  have pair (x y : V) :
      common A x y + D A x y ≤
        (deg A x - 16 + (deg A y - 17) + A x y * (19 - deg A x) +
          A x y * (20 - deg A y) + (if x = y then 33 - deg A x else 0)) := by
    unfold D deficit
    norm_num
    exact le_of_eq (by ring)
  rw [second s h, sub_add_eq_add_sub, unused, ← sum_add_distrib]
  have bound := sum_le_sum (s:=s) fun x _ => sum_le_sum (s:=s) fun y _ => pair x y
  simp only [sum_add_distrib] at bound ⊢
  refine (sub_le_sub bound (le_refl _)).trans (le_of_eq ?_)
  have ea : (∑ x ∈ s, ∑ y ∈ s, (deg A y - 17)) =
      ∑ x ∈ s, (s.card:ℤ) * (deg A x - 17) := by
    rw [sum_comm]
    simp only [sum_const, nsmul_eq_mul]
  have eb : (∑ x ∈ s, ∑ y ∈ s, A x y * (19 - deg A x)) =
      ∑ x ∈ s, contacts A s x * (19 - deg A x) := by
    simp only [contacts, sum_mul]
  have ec : (∑ x ∈ s, ∑ y ∈ s, if x = y then 33 - deg A x else 0) =
      ∑ x ∈ s, (33 - deg A x) := by
    refine sum_congr rfl fun x hx => ?_
    simp [hx]
  rw [ea, eb, contacts_trans s h (fun y => 20 - deg A y), ec]
  simp only [sum_const, nsmul_eq_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring
end LeapsInBounds.Proofs.BookRamsey719
