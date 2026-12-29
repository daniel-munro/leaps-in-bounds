module
public import LeapsInBounds.Proofs.HadamardLocalMoment

/-! A parity restriction and a local moment test for a minimum-cost row. -/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardContrast
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 2500000
variable {n : ℕ} {A : Mat n}

def maxC (n a d K : ℕ) : ℕ :=
  let r := d*(K+a)/(n-a)
  if r%2 = d%2 then r else r-1

theorem parity (h : Normal A) (i j : Fin n) :
    16 ∣ mass A i - 2 * ∑ k, err A i k * A k j := by
  rw [mass,Finset.mul_sum,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro k _
  obtain ⟨t, ht⟩ := h.row i k
  unfold cost
  rw [ht]
  rcases h.sign k j with hj|hj
  · exact ⟨t^2,by rw [hj]; ring⟩
  · exact ⟨t^2+t,by rw [hj]; ring⟩

theorem cap_constant (h : Normal A) (ho : defects Aᵀ ≤ defects A)
    (ha : defects A < n) {i : Fin n} {d K : ℕ}
    (hd : mass A i = 8*(d:ℤ))
    (ht : ∀ k, total A k ^ 2 < ((K:ℤ)+1)^2)
    (c : ℤ) (hc : ∀ j ∈ regular Aᵀ, (∑ k, err A i k * A k j) = c) :
    c^2 ≤ 16*(maxC n (defects A) d K:ℤ)^2 := by
  have hg := card_reg Aᵀ
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (regular Aᵀ).card by omega)
  have dv := parity h i j
  rw [hd,hc j hj] at dv
  have su : ((regular Aᵀ).card:ℤ) * c =
      ∑ k, err A i k * ∑ l ∈ regular Aᵀ, A k l := by
    rw [← nsmul_eq_mul,← sum_const]
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l hl => (hc l hl).symm
  have bound : ((n:ℤ)-defects A)*|c| ≤ 4*d*((K:ℤ)+defects A) := by
    calc
      _ ≤ ((regular Aᵀ).card:ℤ)*|c| := mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
      _ = |((regular Aᵀ).card:ℤ)*c| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      _ ≤ ∑ k, |err A i k * ∑ l ∈ regular Aᵀ, A k l| := by rw [su]; exact abs_sum_le_sum_abs _ _
      _ ≤ (∑ k, |err A i k|) * ((K:ℤ)+defects A) := by
        rw [Finset.sum_mul]
        apply sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((partial_cap h k (ht k)).trans (by omega)) (abs_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have l : 2 * (∑ k, |err A i k|) ≤ mass A i := by
          rw [Finset.mul_sum]
          exact sum_le_sum fun k _ => (charges (h.row i k)).1
        omega
  let r := d*(K+defects A)/(n-defects A)
  have hdv : 4 ∣ c.natAbs := by omega
  obtain ⟨t,ht'⟩ := hdv
  have abs_eq : |c| = 4*(t:ℤ) := by rw [← Int.natCast_natAbs,ht']; simp
  have top : t ≤ r := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n-defects A)).mpr
    have step : (t:ℤ) * ((n:ℤ)-defects A) ≤ (d:ℤ)*(K+defects A) := by
      rw [abs_eq] at bound
      linarith
    have step' : (t:ℤ) * ((n-defects A:ℕ):ℤ) ≤ (d:ℤ)*(K+defects A) := by
      rw [Int.natCast_sub ha.le]
      exact step
    exact_mod_cast step'
  have par : t%2 = d%2 := by
    rcases le_total c 0 with hh | hh
    · rw [abs_of_nonpos hh] at abs_eq
      omega
    · rw [abs_of_nonneg hh] at abs_eq
      omega
  have le : t ≤ maxC n (defects A) d K := by
    change t ≤ (if r%2=d%2 then r else r-1)
    split <;> omega
  have sqle := pow_le_pow_left₀ (abs_nonneg c)
    (show |c| ≤ 4*(maxC n (defects A) d K:ℤ) by omega) 2
  rw [sq_abs,mul_pow] at sqle
  exact sqle

theorem cost_test (h : Normal A) (ho : defects Aᵀ ≤ defects A)
    (ha : defects A < n) (hs : energy A < 8 * (n:ℤ)) {i : Fin n} {d K M L : ℕ}
    (hd : mass A i = 8*(d:ℤ))
    (lo : ∀ k ∈ univ \ regular A, 8*(d:ℤ) ≤ mass A k) (he : energy A ≤ 8*(M:ℤ))
    (ht : ∀ k, total A k ^ 2 < ((K:ℤ)+1)^2)
    {s : ℕ} (ns : (nbr A i).card = s) (pos : 0 < s)
    (hm : (s:ℤ)*(s-1:ℤ) + 8*M - 8*d*((defects A:ℤ)-s) < (L:ℤ)^2)
    (fails : ((n:ℤ)-defects A)*(maxC n (defects A) d K:ℤ)^2 ≤
       (s:ℤ)*((n:ℤ)-defects A*(s:ℤ)-L)) : False := by
  let S := nbr A i
  let w := err A i
  let V := ∑ k ∈ S, w k^2
  have low : 16 * (s:ℤ) ≤ V := by
    have sz : S.card = s := ns
    rw [mul_comm,← sz,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun k hk => (charges (h.row i k)).2.2 (mem_filter.mp hk).2
  have vp : 0 < V := by omega
  obtain ⟨c,hc⟩ := contrast h hs i
  have ub := cap_constant h ho ha hd ht c hc
  have g := card_reg Aᵀ
  obtain ⟨G,sub,hG⟩ := exists_subset_card_eq
    (show n - defects A ≤ (regular Aᵀ).card by omega)
  have hc' (j : Fin n) (hj : j ∈ G) : value A S w j = c := by
    rw [← hc j (sub hj)]
    apply sum_subset (subset_univ _)
    intro k _ hk
    have hz : w k = 0 := by by_contra e; exact hk (mem_filter.mpr ⟨mem_univ _,e⟩)
    change w k * A k j = 0
    rw [hz,zero_mul]
  have up := local_upper h S G w c hc'
  rw [local_identity h S w,hG,Int.natCast_sub ha.le,
      show S.card = s from ns,sub_sub_cancel] at up
  change (n:ℤ)*V + cross A S w ≤ ((n:ℤ)-defects A)*c^2 + (defects A:ℤ)*(s*V) at up
  have res := cost_reserve h lo S rfl
  rw [show S.card = s from ns] at res
  have norm : (∑ k ∈ S, ∑ l ∈ S, off A k l ^ 2) < (L:ℤ)^2 := by omega
  have strict : cross A S w ^ 2 < (V*(L:ℤ))^2 := by
    rw [mul_pow]
    exact (local_cs A S w).trans_lt (mul_lt_mul_of_pos_left norm (sq_pos_of_pos vp))
  have lb : -(V*(L:ℤ)) < cross A S w := by
    by_contra! bad
    have x := pow_le_pow_left₀ (by positivity : 0 ≤ V*(L:ℤ))
      (show V*(L:ℤ) ≤ -cross A S w by omega) 2
    rw [neg_sq] at x
    omega
  have c1 := mul_le_mul_of_nonneg_left ub (show 0 ≤ (n:ℤ)-defects A by omega)
  have ok : 0 ≤ (n:ℤ)-defects A*(s:ℤ)-L := by
    have nn : 0 ≤ ((n:ℤ)-defects A)*(maxC n (defects A) d K:ℤ)^2 :=
      mul_nonneg (by omega) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right (nn.trans fails) (by omega)
  have c2 := mul_le_mul_of_nonneg_right low ok
  linarith only [up,lb,c1,c2,fails]

end LeapsInBounds.Proofs.HadamardContrast
