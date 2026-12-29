module
public import LeapsInBounds.Proofs.HadamardIncidence

/-!
# Minimum support and a refined projection bound

An error row of minimum nonempty support forces a charge on every other
irregular row. Subtract these charges before bounding the largest row
sum. Sum the coordinate projection only over that minimum support.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardIncidence
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 2000000
variable {n : ℕ} {A : Mat n}

def nbr (A : Mat n) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => err A i j ≠ 0

theorem nbr_subset (h : Normal A) (i : Fin n) : nbr A i ⊆ univ \ regular A := by
  intro j hj
  refine mem_sdiff.mpr ⟨mem_univ _,fun hn => (mem_filter.mp hj).2 ?_⟩
  rw [err_comm]
  exact (regular_iff h j).mp hn i

theorem nbr_mass (h : Normal A) (i : Fin n) : 8 * ((nbr A i).card:ℤ) ≤ mass A i := by
  calc
    _ = ∑ _j ∈ nbr A i, (8:ℤ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ j ∈ nbr A i, cost A i j :=
      sum_le_sum fun _ hj => cost_floor h (mem_filter.mp hj).2
    _ ≤ mass A i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => cost_nn h i j)

theorem residual (h : Normal A) {s : ℕ}
    (lo : ∀ i ∈ univ \ regular A, s ≤ (nbr A i).card) (k : Fin n) :
    mass A k + 8 * (s:ℤ) * ((defects A:ℤ) - 1) ≤ energy A := by
  let S := (univ \ regular A).erase k
  have hc : (defects A:ℤ) - 1 ≤ (S.card:ℤ) := by
    unfold S
    by_cases hmem : k ∈ univ \ regular A
    · rw [card_erase_of_mem hmem,card_bad]
      omega
    · rw [erase_eq_of_notMem hmem,card_bad]
      omega
  have sub : S ⊆ univ.erase k := erase_subset_erase k (subset_univ _)
  have step : 8 * (s:ℤ) * ((defects A:ℤ)-1) ≤ ∑ j ∈ univ.erase k, mass A j := by
    calc
      _ ≤ 8 * (s:ℤ) * (S.card:ℤ) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = ∑ _j ∈ S, 8 * (s:ℤ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ j ∈ S, mass A j := by
        apply sum_le_sum
        intro j hj
        have ll := lo j (mem_erase.mp hj).2
        have hh := nbr_mass h j
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => mass_nn h j)
  unfold energy
  rw [← add_sum_erase _ _ (mem_univ k)]
  omega

theorem fine_cap (h : Normal A) (i : Fin n) :
    2 * total A i ^ 2 ≤ 4 * (n:ℤ) - 2 + energy A + 2 * mass A i := by
  have he : -(2 * ∑ j, ∑ l, A i j * A i l * err Aᵀ j l) ≤ energy Aᵀ := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply sum_le_sum
    intro j _
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply sum_le_sum
    intro l _
    have hh := (charges (h.col j l)).1
    have h₁ := le_abs_self (err Aᵀ j l)
    have h₂ := neg_le_abs (err Aᵀ j l)
    unfold cost
    rcases h.sign i j with hj|hj <;> rcases h.sign i l with hl|hl <;>
      rw [hj,hl] <;> linarith
  rw [energy_eq h.sign] at he
  linarith [total_identity h.sign i]

theorem partial_cap (h : Normal A) {K : ℕ} (i : Fin n)
    (ht : total A i ^ 2 < ((K:ℤ)+1)^2) :
    |∑ j ∈ regular Aᵀ, A i j| ≤ K + (defects Aᵀ:ℤ) := by
  have ht' : |total A i| ≤ (K:ℤ) := by
    by_contra! hlt
    have hpow := pow_le_pow_left₀ (show 0 ≤ (K:ℤ) + 1 by omega)
      (show (K:ℤ)+1 ≤ |total A i| by omega) 2
    rw [sq_abs] at hpow
    omega
  have hx : |∑ j ∈ univ \ regular Aᵀ, A i j| ≤ (defects Aᵀ:ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hy (j : Fin n) : |A i j| = 1 := by
      rcases h.sign i j with u|u <;> simp [u]
    simp [hy,card_bad]
  have hy : ∑ j ∈ regular Aᵀ, A i j = total A i - ∑ j ∈ univ \ regular Aᵀ, A i j := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact sum_sdiff (subset_univ _)
  rw [hy]
  exact (abs_sub _ _).trans (add_le_add ht' hx)

theorem support_project (h : Normal A) (hn : 2 ≤ n) (hs : energy A < 8 * (n:ℤ))
    {K : ℕ} (ht : ∀ k, total A k ^ 2 < ((K:ℤ)+1)^2)
    {i : Fin n} (hi : i ∉ regular A) :
    scaleFactor n (defects Aᵀ) ≤ ((nbr A i).card:ℤ) * allowance n (defects Aᵀ) K := by
  let W := ∑ j, err A i j ^ 2
  obtain ⟨k,hk⟩ := bad_entry h hi
  have hw : 0 < W := (by decide : (0:ℤ)<16).trans_le (hk.trans
    (single_le_sum (f:=fun j => err A i j ^ 2) (s:=univ) (fun _ _ => sq_nonneg _) (mem_univ k)))
  have sub : ∑ j ∈ nbr A i, err A i j ^ 2 = W := by
    apply sum_subset (subset_univ _)
    intro j hj hnot
    have hz : err A i j = 0 := by
      by_contra ne
      exact hnot (mem_filter.mpr ⟨hj,ne⟩)
    simp [hz]
  apply le_of_mul_le_mul_right _ hw
  calc
    _ = ∑ j ∈ nbr A i, scaleFactor n (defects Aᵀ) * err A i j ^ 2 := by
      rw [← Finset.mul_sum,sub]
    _ ≤ ∑ _j ∈ nbr A i, allowance n (defects Aᵀ) K * W := by
      apply sum_le_sum
      intro j _
      have cp := projection h hn hs i j
      rw [card_reg] at cp
      have hh := pow_le_pow_left₀ (abs_nonneg _) (partial_cap h j (ht j)) 2
      rw [sq_abs] at hh
      exact cp.trans (mul_le_mul_of_nonneg_right (add_le_add_right hh _) hw.le)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

end LeapsInBounds.Proofs.HadamardIncidence
