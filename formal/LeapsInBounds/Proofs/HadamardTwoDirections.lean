module
public import LeapsInBounds.Proofs.HadamardThin

/-!
# Minimum support and a refined projection bound

An error row of minimum positive cost forces a charge on every other
irregular row. Subtract these charges before bounding the largest row
sum. Account for both independent directions forced by any nonzero error.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardContrast
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 2000000
variable {n : ℕ} {A : Mat n}

theorem residual (h : Normal A) {s : ℕ}
    (lo : ∀ i ∈ univ \ regular A, 8 * (s:ℤ) ≤ mass A i) (k : Fin n) :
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

/-- Row space vectors perpendicular to differences of regular columns. -/
def silent (A : Mat n) (w : Fin n → ℤ) : Prop :=
  ∀ u : Fin n → ℤ, (∑ j ∈ regular Aᵀ, u j) = 0 →
    ∑ k, w k * (∑ j ∈ regular Aᵀ, u j * A k j) = 0

theorem linear {w z : Fin n → ℤ} (x y : ℤ) (hw : silent A w) (hz : silent A z) :
    silent A (fun k => x*w k + y*z k) := by
  intro u hu
  simp only [add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,hw u hu,hz u hu,mul_zero,zero_add]

/-- The same scaled projection as in HadamardGapProjection, for a
linear combination of error rows. -/
theorem silent_cap (h : Normal A) (hn : 2 ≤ n) (hs : energy A < 8 * (n:ℤ))
    {K : ℕ} (ht : ∀ j, total A j ^ 2 < ((K:ℤ)+1)^2)
    (w : Fin n → ℤ) (hw : silent A w) (k : Fin n) :
    scaleFactor n (defects Aᵀ) * w k ^ 2 ≤
      allowance n (defects Aᵀ) K * ∑ l, w l ^ 2 := by
  let S := regular Aᵀ
  let g : ℤ := S.card
  let a := ∑ j ∈ S, A k j
  let u (j : Fin n) := g * A k j - a
  let v (l : Fin n) := ∑ j ∈ S, u j * A l j
  have hg : 0 < g := by
    have hx := defect_floor h.swap
    rw [energy_eq h.sign] at hx
    dsimp [g,S]
    rw [card_reg]
    omega
  have hu : ∑ j ∈ S, u j = 0 := by
    simp only [u,sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
    exact sub_self (g * a)
  have vk : v k = g^2 - a^2 := by
    have term (j : Fin n) : u j * A k j = g - a * A k j := by
      unfold u
      rw [sub_mul,mul_assoc,← sq,sqsign h.sign, mul_one]
    unfold v
    simp_rw [term]
    rw [sum_sub_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,sq,sq]
  have hu2 : ∑ j ∈ S, u j ^ 2 = g * v k := by
    have term (j : Fin n) : u j ^ 2 = g * (u j * A k j) - a * u j := by
      unfold u
      ring
    simp_rw [term]
    rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hu,mul_zero,sub_zero]
  have hv : ∑ l, v l ^ 2 = (g * (n-1:ℤ)) * v k := by
    have hv' := centered_norm h u hu
    rw [hu2] at hv'
    exact hv'.trans (by ring)
  have hr : 0 < g * (n-1:ℤ) := mul_pos hg (by omega)
  have cp := cauchy_projection w v k _ hr (hw u hu) hv
  rw [vk] at cp
  have ar : g * (n-1:ℤ) - (g^2-a^2) = ((defects Aᵀ:ℤ)-1) * g + a^2 := by
    unfold g S
    rw [card_reg]
    ring
  rw [ar] at cp
  unfold g S a at cp
  rw [card_reg] at cp
  have hh := pow_le_pow_left₀ (abs_nonneg _) (partial_cap h k (ht k)) 2
  rw [sq_abs] at hh
  exact cp.trans (mul_le_mul_of_nonneg_right (add_le_add_right hh _) (by positivity))

/-- Two independent errors cost two dimensions. Orthogonalize them
without division and use a weighted combination at each coordinate. -/
theorem pair_cap (h : Normal A) (hn : 2 ≤ n) (hs : energy A < 8 * (n:ℤ))
    {K : ℕ} (ht : ∀ k, total A k ^ 2 < ((K:ℤ)+1)^2)
    (hp : 0 < energy A) {i j : Fin n} (e : err A i j ≠ 0) :
    2 * scaleFactor n (defects Aᵀ) ≤ (defects A:ℤ) * allowance n (defects Aᵀ) K := by
  let w := err A i
  let v := err A j
  let W := ∑ l, w l ^ 2
  let B := ∑ l, v l * w l
  let z (l : Fin n) := W * v l + (-B) * w l
  let Z := ∑ l, z l ^ 2
  let T := scaleFactor n (defects Aᵀ)
  let P := allowance n (defects Aᵀ) K
  let U := univ \ regular A
  have hw : silent A w := perpendicular h hs i
  have hv : silent A v := perpendicular h hs j
  have hz : silent A z := linear W (-B) hv hw
  have wp : 0 < W := lt_of_lt_of_le (sq_pos_of_ne_zero e)
    (single_le_sum (s:=univ) (f:=fun l => w l ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
  have zi : z i ≠ 0 := by
    unfold z w v
    rw [err_diag h.sign, mul_zero,add_zero,err_comm A j i]
    exact mul_ne_zero wp.ne' e
  have zp : 0 < Z := lt_of_lt_of_le (sq_pos_of_ne_zero zi)
    (single_le_sum (s:=univ) (f:=fun l => z l ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have orth : ∑ l, w l * z l = 0 := by
    have sz : ∑ l, z l * w l = 0 := by
      simp only [z,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,← sq]
      change W * B + (-B) * W = 0
      ring
    simpa only [mul_comm] using sz
  let L (k : Fin n) := Z*w k^2 + W*z k^2
  have step (k : Fin n) : T * L k ≤ P * (W * Z) := by
    let x := Z*w k
    let y := W*z k
    let u (l : Fin n) := x*w l + y*z l
    have uk : u k = L k := by unfold L u x y; ring
    have nu : (∑ l, u l^2) = L k * (W * Z) := by
      have term (l : Fin n) : u l ^ 2 =
          x^2*w l^2 + y^2*z l^2 + (2*x*y)*(w l*z l) := by unfold u; ring
      simp_rw [term]
      rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,orth]
      change x^2*W + y^2*Z + 2*x*y*0 = L k * (W*Z)
      unfold L x y
      ring
    have c := silent_cap h hn hs ht u (linear x y hw hz) k
    rw [uk,nu] at c
    have lp : 0 ≤ L k := by unfold L; positivity
    rcases lp.eq_or_lt with h0 | lpos
    · rw [← h0,mul_zero]
      exact mul_nonneg (allowance_nonneg h hp K) (mul_pos wp zp).le
    · apply le_of_mul_le_mul_right _ lpos
      convert c using 1 <;> ring
  have sl : ∑ l ∈ U, L l = 2 * (W*Z) := by
    have sub : ∑ l ∈ U, L l = ∑ l, L l := by
      apply sum_subset (subset_univ _)
      intro l _ hl
      have hr : l ∈ regular A := by by_contra bad; exact hl (mem_sdiff.mpr ⟨mem_univ _,bad⟩)
      have hi : w l = 0 := by unfold w; rw [err_comm]; exact (regular_iff h l).mp hr i
      have hj : v l = 0 := by unfold v; rw [err_comm]; exact (regular_iff h l).mp hr j
      simp [L,z,hi,hj]
    rw [sub]
    simp only [L,sum_add_distrib,← Finset.mul_sum]
    change Z * W + W * Z = _
    ring
  have allk := sum_le_sum (s:=U) (fun k _ => step k)
  rw [← Finset.mul_sum,sl,sum_const,nsmul_eq_mul,show U.card = defects A from card_bad A] at allk
  apply le_of_mul_le_mul_right _ (mul_pos wp zp)
  convert allk using 1 <;> ring

end LeapsInBounds.Proofs.HadamardContrast
