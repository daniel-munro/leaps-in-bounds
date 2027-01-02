module

public import LeapsInBounds.Proofs.BookRamsey719.Pages

@[expose] public section

/-!
# Charging the losses on pairs of pages
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o v : V} {k : ℤ}

theorem cn (h : Avoiding 6 18 A) (s : Finset V) (i : V) : 0 ≤ contacts A s i :=
  sum_nonneg fun x _ => nonneg h i x

theorem page_subset (A : Graph) (o v : V) : pages A o v ⊆ redNeighbors A o :=
  fun _ hx => mem_redNeighbors.mpr (mem_redCommon.mp hx).1

theorem missing_le (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ k) (o v : V) :
    missing A o v k ≤ near A k o := by
  rw [← near_nei h]
  exact sum_le_sum_of_subset_of_nonneg (page_subset A o v) fun x _ _ => sub_nonneg.mpr (mx x)

theorem missing_nn (mx : ∀ i, deg A i ≤ k) (o v : V) :
    0 ≤ missing A o v k := sum_nonneg fun x _ => sub_nonneg.mpr (mx x)

/-- Average the two ways of charging an ordered adjacent pair. -/
theorem tax_sum (h : Avoiding 6 18 A) (s : Finset V) (k t u : ℤ) :
    ∑ i ∈ s, tax A s k t u i =
      ∑ i ∈ s, ((39-2*k+4*t-2*u+loss A k i)*contacts A s i +
        (∑ j ∈ s, A i j * loss A k j) - contacts A s i*(contacts A s i-1)) := by
  rw [sum_sub_distrib (s:=s), sum_add_distrib, contacts_trans s h, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by dsimp [tax]; ring

theorem contact_losses (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ k) (s : Finset V)
    {i : V} (hi : i ∈ s) :
    (∑ j ∈ s, A i j * loss A k j) + loss A k i ≤ ∑ j ∈ s, loss A k j := by
  have t (j : V) : A i j * loss A k j + (if i = j then loss A k i else 0) ≤ loss A k j := by
    by_cases e : i = j
    · subst j; simp [h.loopless]
    rw [ite_eq_right e, add_zero]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (mx j)) (bit h i j)
  have r := sum_le_sum (s:=s) fun j _ => t j
  simpa only [sum_add_distrib, sum_ite_eq, ite_eq_left hi] using r

theorem contact_loss_cap (h : Avoiding 6 18 A) (s : Finset V) (k m : ℤ)
    (cap : ∀ i, loss A k i ≤ m) (i : V) :
    (∑ j ∈ s, A i j * loss A k j) ≤ contacts A s i * m := by
  rw [contacts, sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cap j) (nonneg h i j)

private theorem pay24 (r a z : ℤ) (rn : 0 ≤ r) (an : 0 ≤ a) (au : a ≤ 10)
    (c : z + a ≤ 25) (w : z ≤ r*10) :
    2*((-15+a)*r + z - r*(r-1)) ≤ a := by
  interval_cases a <;> by_cases p : r ≤ 1
  all_goals first | (interval_cases r <;> omega) | nlinarith

theorem tax24 (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 24) (cap : ∀ i, loss A 24 i ≤ 10)
    (m : missing A o v 24 ≤ 25) :
    2 * ∑ i ∈ pages A o v, tax A (pages A o v) 24 1 5 i ≤ 25 := by
  let s := pages A o v
  rw [tax_sum h, mul_sum]
  refine le_trans (b:=∑ i ∈ s, loss A 24 i) (sum_le_sum fun i hi => ?_) m
  exact pay24 _ _ _ (cn h s i) (sub_nonneg.mpr (mx i)) (cap i)
    ((contact_losses h mx s hi).trans m) (contact_loss_cap h s 24 10 cap i)

theorem tax23 (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (cap : ∀ i, loss A 23 i ≤ 6)
    {q t u p : ℤ} (oq : common A o v = q) (cnst : 7-4*t+2*u ≥ 6)
    (pn : 0 ≤ p) (m : missing A o v 23 ≤ 7-4*t+2*u+p) :
    ∑ i ∈ pages A o v, tax A (pages A o v) 23 t u i ≤ q*p := by
  let s := pages A o v
  have sc : (s.card:ℤ) = q := (card_redCommon h o v).trans oq
  rw [tax_sum h]
  refine le_trans (b:=∑ _ ∈ s, p) (sum_le_sum fun i hi => ?_) (by rw [sum_const,nsmul_eq_mul,sc])
  have r := cn h s i
  have w := contact_loss_cap h s 23 6 cap i
  have z := (contact_losses h mx s hi).trans m
  have a := cap i
  by_cases rr : contacts A s i = 0
  · change _ ≤ contacts A s i * 6 at w
    change _ * contacts A s i + _ - contacts A s i * (contacts A s i - 1) ≤ _
    rw [rr] at w ⊢
    linarith only [w,pn]
  have : 0 ≤ contacts A s i-1 := by omega
  change _ * contacts A s i + _ - contacts A s i * (contacts A s i - 1) ≤ _
  nlinarith only [z,mul_nonneg (show 0 ≤ 7-4*t+2*u-loss A 23 i by omega) this,
    mul_nonneg r this]
end LeapsInBounds.Proofs.BookRamsey719
