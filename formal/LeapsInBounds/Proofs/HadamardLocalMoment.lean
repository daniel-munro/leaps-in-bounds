module
public import LeapsInBounds.Proofs.HadamardTwoDirections

/-!
# The second moment of a single error row on the sign columns

Use the actual, integral constant on regular columns. The complement
can account for only s times the row square norm per column. On the
support S of the chosen row, the off-diagonal Gram matrix has a
Frobenius budget left after other irregular rows have been charged.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardContrast
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 2600000
variable {n : ℕ} {A : Mat n}

def off (A : Mat n) (k l : Fin n) : ℤ := if k = l then 0 else corr A k l

def value (A : Mat n) (S : Finset (Fin n)) (w : Fin n → ℤ) (j : Fin n) :=
  ∑ k ∈ S, w k * A k j

def cross (A : Mat n) (S : Finset (Fin n)) (w : Fin n → ℤ) :=
  ∑ k ∈ S, ∑ l ∈ S, w k * w l * off A k l

theorem local_identity (h : Normal A) (S : Finset (Fin n)) (w : Fin n → ℤ) :
    (∑ j, value A S w j ^ 2) = (n:ℤ) * (∑ k ∈ S, w k^2) + cross A S w := by
  have expand (j : Fin n) :
      value A S w j ^ 2 = ∑ k ∈ S, ∑ l ∈ S, w k * w l * (A k j * A l j) := by
    rw [value,sq,Finset.sum_mul]
    apply sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  simp_rw [expand]
  rw [sum_comm,cross,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  have eq (l : Fin n) : (∑ j, w k * w l * (A k j * A l j)) =
      (if k = l then (n:ℤ) * w k ^ 2 else 0) + w k * w l * off A k l := by
    rw [← Finset.mul_sum]
    change w k * w l * corr A k l = _
    by_cases e : k = l
    · subst l; simp only [off,diagonal h.sign,ite_true]; ring
    · simp [off,e]
  simp_rw [eq]
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left hk]

theorem local_cs (A : Mat n) (S : Finset (Fin n)) (w : Fin n → ℤ) :
    cross A S w ^ 2 ≤ (∑ k ∈ S, w k^2)^2 *
      (∑ k ∈ S, ∑ l ∈ S, off A k l ^ 2) := by
  have cs := sum_mul_sq_le_sq_mul_sq (S ×ˢ S)
      (fun p => w p.1 * w p.2) (fun p => off A p.1 p.2)
  rw [sum_product,sum_product,sum_product] at cs
  have ww : (∑ k ∈ S, ∑ l ∈ S, (w k*w l)^2) = (∑ k ∈ S, w k^2)^2 := by
    simp only [mul_pow,← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [ww] at cs
  exact cs

theorem cost_reserve (h : Normal A) {d : ℕ}
    (lo : ∀ k ∈ univ \ regular A, 8 * (d:ℤ) ≤ mass A k)
    {i : Fin n} (S : Finset (Fin n)) (defS : S = nbr A i) :
    (∑ k ∈ S, ∑ l ∈ S, off A k l ^ 2) ≤
      (S.card:ℤ)*(S.card-1:ℤ) + energy A - 8*d*((defects A:ℤ)-S.card) := by
  let B := univ \ regular A
  have sub : S ⊆ B := defS.symm ▸ nbr_subset h i
  have one (k : Fin n) (hk : k ∈ S) :
      (∑ l ∈ S, off A k l ^ 2) ≤ ((S.card:ℤ)-1) + mass A k := by
    have eq (l : Fin n) : off A k l ^ 2 = (1 - (if k=l then 1 else 0)) + cost A k l := by
      by_cases e : k=l
      · subst l; simp [off,cost_diag h.sign]
      · unfold off cost err
        rw [ite_eq_right e,ite_eq_right e,ite_eq_right e]
        ring
    simp_rw [eq]
    rw [sum_add_distrib,sum_sub_distrib,sum_ite_eq,ite_eq_left hk,sum_const,nsmul_eq_mul,mul_one]
    exact add_le_add (le_refl _) (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun l _ _ => cost_nn h k l))
  have sum1 := sum_le_sum one
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at sum1
  have sum2 : (∑ _k ∈ B \ S, 8 * (d:ℤ)) ≤ ∑ k ∈ B \ S, mass A k :=
    sum_le_sum fun k hk => lo k (mem_sdiff.mp hk).1
  have hc : ((B \ S).card:ℤ) = defects A - (S.card:ℤ) := by
    have hm := card_sdiff_add_card_eq_card sub
    have hb : B.card = defects A := card_bad A
    omega
  rw [sum_const,nsmul_eq_mul,hc,mul_comm] at sum2
  have sum3 : (∑ k ∈ B, mass A k) ≤ energy A :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => mass_nn h k
  have sum4 := sum_sdiff (f:=mass A) sub
  linarith

theorem local_upper (h : Normal A) (S G : Finset (Fin n)) (w : Fin n → ℤ) (c : ℤ)
    (hc : ∀ j ∈ G, value A S w j = c) :
    (∑ j, value A S w j ^ 2) ≤ (G.card:ℤ) * c^2 +
      ((n:ℤ)-G.card) * ((S.card:ℤ) * ∑ k ∈ S, w k ^ 2) := by
  have one (j : Fin n) : value A S w j ^ 2 ≤ (S.card:ℤ) * ∑ k ∈ S, w k ^ 2 := by
    have cs := sum_mul_sq_le_sq_mul_sq S w (fun k => A k j)
    simp only [sqsign h.sign,sum_const,nsmul_eq_mul,mul_one] at cs
    exact cs.trans_eq (mul_comm _ _)
  have sum1 := sum_le_sum (s:=univ \ G) (fun j _ => one j)
  have hg : ((univ \ G).card:ℤ) = n - (G.card:ℤ) := by
    have hh := card_sdiff_add_card_eq_card (subset_univ G)
    rw [card_univ,Fintype.card_fin] at hh
    omega
  rw [sum_const,nsmul_eq_mul,hg] at sum1
  have sum2 : (∑ j ∈ G, value A S w j ^ 2) = (G.card:ℤ) * c^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun j hj => by rw [hc j hj]
  rw [← sum_sdiff (s₁:=G) (subset_univ _),sum2,add_comm]
  exact add_le_add (le_refl _) sum1

end LeapsInBounds.Proofs.HadamardContrast
