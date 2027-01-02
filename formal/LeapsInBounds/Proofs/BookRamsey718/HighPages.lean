module

public import LeapsInBounds.Proofs.BookRamsey718.Outer

@[expose] public section

/-!
# An edge attaining the page cap has at most three high pages
-/

namespace LeapsInBounds.Proofs.BookRamsey718

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o v : V}

/-- Any two members of T have at most one common neighbour in R. -/
theorem packing (h : Avoiding 6 17 A) (T R : Finset V)
    (pair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∑ w ∈ R, A w x * A w y ≤ 1) :
    2*((∑ x ∈ T, contacts A R x) - (R.card:ℤ)) ≤ (T.card:ℤ)*(T.card-1:ℤ) := by
  let z := contacts A T
  have eq : (∑ x ∈ T, contacts A R x) = ∑ w ∈ R, z w := by
    unfold contacts
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => h.symm x w
  have sq : ∑ w ∈ R, z w * z w = ∑ x ∈ T, ∑ y ∈ T, ∑ w ∈ R, A w x * A w y := by
    simp only [z,contacts,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun w _ => mul_comm _ _
  have dots (x) (hx : x ∈ T) (y) (hy : y ∈ T) : (∑ w ∈ R, A w x * A w y) ≤
      1 + (if x = y then contacts A R x - 1 else 0) := by
    by_cases m : x = y
    · subst y
      rw [ite_eq_left rfl,add_sub_cancel]
      exact le_of_eq (sum_congr rfl fun w _ => by
        rw [h.symm x w]; rcases h.binary w x with d|d <;> simp [d])
    rw [ite_eq_right m,add_zero]
    exact pair x hx y hy m
  have ub (x) (hx : x ∈ T) :
      (∑ y ∈ T, ∑ w ∈ R, A w x * A w y) ≤ (T.card:ℤ) + (contacts A R x - 1) := by
    have c := sum_le_sum (dots x hx)
    simpa only [sum_add_distrib,sum_ite_eq,hx,ite_true,sum_const,nsmul_eq_mul,mul_one] using c
  have b := sum_le_sum ub
  rw [← sq,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,eq] at b
  have lo (w) (_ : w ∈ R) : 3*z w-2 ≤ z w * z w := by
    have d := phi_nn 1 (z w)
    unfold phi at d
    linarith only [d]
  have a := sum_le_sum lo
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at a
  rw [eq]
  linarith only [a,b]

def high (A : Graph) (s : Finset V) := s.filter (fun i => deg A i = 22)

@[simp] theorem mem_high {s : Finset V} {x : V} :
    x ∈ high A s ↔ x ∈ s ∧ deg A x = 22 := mem_filter

theorem high_pages (h : Avoiding 6 17 A) (cap : ∀ i, loss A 22 i ≤ 4)
    (e : A o v = 1) (ho : deg A o = 22) (hv : deg A v = 22) (q : common A o v = 6) :
    ((high A (pages A o v)).card:ℤ) ≤ 3 := by
  let R := outer A o v
  let P := pages A o v
  let T := high A P
  have sub : T ⊆ P := filter_subset _ _
  have ub : (T.card:ℤ) ≤ 6 := by
    have sc : (P.card:ℤ) = 6 := (card_redCommon h o v).trans q
    exact (Int.ofNat_le.mpr (card_le_card sub)).trans sc.le
  have g : ∑ x ∈ T, (D A o x + D A v x) ≤ 3 :=
    (sum_le_sum_of_subset_of_nonneg sub
      (fun x _ _ => add_nonneg (dn h o x) (dn h v x))).trans (gaps_le h cap e ho hv q)
  have r := packing h T R (fun _ hx _ hy =>
    outer_pair h e cap ho hv (mem_high.mp hx).1 (mem_high.mp hy).1
      (mem_high.mp hx).2 (mem_high.mp hy).2)
  have b (x) (hx : x ∈ T) : contacts A R x = 10 - (D A o x + D A v x) :=
    outer_count h e cap ho hv (mem_high.mp hx).1 (mem_high.mp hx).2
  have rc : (R.card:ℤ) = 30 := outer_card h e ho hv q
  rw [sum_congr rfl b,sum_sub_distrib,sum_const,nsmul_eq_mul,rc] at r
  change (T.card:ℤ) ≤ 3
  by_contra! c
  have a : 4 ≤ (T.card:ℤ) := by omega
  nlinarith only [r,g,a,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr ub)]
end LeapsInBounds.Proofs.BookRamsey718
