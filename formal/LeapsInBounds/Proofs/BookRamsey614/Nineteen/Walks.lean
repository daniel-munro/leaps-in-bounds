module

public import LeapsInBounds.Proofs.BookRamsey614.Nineteen.Classes

@[expose] public section

/-!
# Path sums across disjoint classes
-/

namespace LeapsInBounds.Proofs.BookRamsey614.Nineteen

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {s : ℤ}
variable {A : Fin N → Fin N → ℤ}

theorem offdiag (S : Finset (Fin N)) (f : Fin N → Fin N → ℤ) (k : ℤ)
    (p : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i j ≤ k) :
    (∑ i ∈ S, ∑ j ∈ S, f i j) - ∑ i ∈ S, f i i ≤ k*(S.card:ℤ)*((S.card:ℤ)-1) := by
  let g (i j : Fin N) := k + if i=j then f i i - k else 0
  have z (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) : f i j ≤ g i j := by
    by_cases e : i = j
    · subst j; simp [g]
    · simpa [g,e] using p i hi j hj e
  have row (i : Fin N) (hi : i ∈ S) : (∑ j ∈ S, g i j) = S.card*k + (f i i-k) := by
    simp [g,sum_add_distrib,hi]
  have tot : (∑ i ∈ S, ∑ j ∈ S, g i j) = k*(S.card:ℤ)*((S.card:ℤ)-1) + ∑ i ∈ S, f i i := by
    rw [sum_congr rfl (fun i hi => row i hi)]
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have u (i : Fin N) (hi : i ∈ S) := sum_le_sum (s:=S) (z i hi)
  linarith only [sum_le_sum (s:=S) u,tot]

variable (h : Avoiding 5 s A)
include h

theorem bridge (S T : Finset (Fin N)) : (∑ x ∈ S, cdeg A T x) = ∑ y ∈ T, cdeg A S y := by
  simp only [cdeg]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => h.symm x y

theorem ct_sum (S : Finset (Fin N)) (x y : Fin N) : ct A S x y = ∑ z ∈ S, A z x * A z y := by
  unfold ct J
  rw [← sum_boole]
  refine sum_congr rfl fun z _ => ?_
  rw [h.symm z x,h.symm z y]
  rcases h.binary x z with p|p <;> rcases h.binary y z with q|q <;> simp [p,q]

theorem ct_diag (S : Finset (Fin N)) (x : Fin N) : ct A S x x = cdeg A S x := by
  rw [ct_sum h,cdeg]
  refine sum_congr rfl fun z _ => ?_
  rw [h.symm z x]
  rcases h.binary x z with p|p <;> simp [p]

theorem walks (S T U : Finset (Fin N)) :
    (∑ x ∈ S, ∑ y ∈ T, ct A U x y) = ∑ z ∈ U, cdeg A S z * cdeg A T z := by
  have row (x : Fin N) : (∑ y ∈ T, ct A U x y) = ∑ z ∈ U, A z x * cdeg A T z := by
    simp_rw [ct_sum h]
    rw [sum_comm]
    simp only [cdeg,← mul_sum]
  simp_rw [row]
  rw [sum_comm]
  simp only [cdeg,← sum_mul]

theorem within (S T U : Finset (Fin N)) (a b d k : ℤ)
    (p : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a*ct A T i j + b*ct A U i j + d*A i j ≤ k) :
    a*(∑ z ∈ T, cdeg A S z * (cdeg A S z - 1)) +
    b*(∑ z ∈ U, cdeg A S z * (cdeg A S z - 1)) +
    d*(∑ i ∈ S, cdeg A S i) ≤ k*(S.card:ℤ)*((S.card:ℤ)-1) := by
  have q := offdiag S (fun i j => a*ct A T i j + b*ct A U i j + d*A i j) k p
  simp only [sum_add_distrib,← mul_sum,walks h,ct_diag h,h.loopless,mul_zero,add_zero] at q
  rw [bridge h S T,bridge h S U] at q
  simp only [mul_sub,mul_one,sum_sub_distrib]
  change _ + d*(∑ i ∈ S, ∑ j ∈ S, A i j) ≤ _
  linarith

theorem across (S T U W : Finset (Fin N)) (a b d k : ℤ)
    (p : ∀ i ∈ S, ∀ j ∈ T, a*ct A U i j + b*ct A W i j + d*A i j ≤ k) :
    a*(∑ z ∈ U, cdeg A S z * cdeg A T z) + b*(∑ z ∈ W, cdeg A S z * cdeg A T z) +
      d*(∑ i ∈ S, cdeg A T i) ≤ k*(S.card:ℤ)*(T.card:ℤ) := by
  have q := sum_le_sum (s:=S) (fun i hi => sum_le_sum (s:=T) (p i hi))
  simp only [sum_add_distrib,← mul_sum,walks h,sum_const,nsmul_eq_mul] at q
  exact q.trans_eq (by ring)

end LeapsInBounds.Proofs.BookRamsey614.Nineteen
