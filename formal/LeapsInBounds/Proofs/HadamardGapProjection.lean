module

public import LeapsInBounds.Proofs.HadamardGapEnergy

/-!
# Projecting away the regular columns

On the regular columns all the inner products of a fixed error row
are equal. Subtract the mean of the coefficients to obtain vectors
perpendicular to that row, then apply Cauchy-Schwarz. All sums are
scaled to keep the projection in the integers.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardGap
open LeapsInBounds.HadamardMaxdet Matrix Finset

set_option maxHeartbeats 900000

variable {n : ℕ} {A : Mat n}

theorem centered_norm (h : Normal A) (u : Fin n → ℤ)
    (hu : ∑ j ∈ regular Aᵀ, u j = 0) :
    ∑ k, (∑ j ∈ regular Aᵀ, u j * A k j) ^ 2 =
      ((n:ℤ)-1) * ∑ j ∈ regular Aᵀ, u j ^ 2 := by
  let S := regular Aᵀ
  have eq (k : Fin n) :
      (∑ j ∈ S, u j * A k j) ^ 2 =
      ∑ j ∈ S, ∑ l ∈ S, u j * u l * (A k j * A k l) := by
    rw [sq,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  change ∑ k, (∑ j ∈ S, u j * A k j) ^ 2 = ((n:ℤ)-1) * ∑ j ∈ S, u j ^ 2
  simp_rw [eq]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, good_corr h hj]
  change ∑ j ∈ S, u j = 0 at hu
  simp only [mul_add,mul_one, mul_ite,mul_zero,sum_add_distrib,
    sum_ite_eq, hj, ite_true, ← Finset.mul_sum, hu]
  ring

theorem perpendicular (h : Normal A) (hs : energy A < 8 * (n:ℤ))
    (i : Fin n) (u : Fin n → ℤ) (hu : ∑ j ∈ regular Aᵀ, u j = 0) :
    ∑ k, err A i k * (∑ j ∈ regular Aᵀ, u j * A k j) = 0 := by
  obtain ⟨c,hc⟩ := contrast h hs i
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ regular Aᵀ, u j * c := by
      apply sum_congr rfl
      intro j hj
      rw [← hc j hj, Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = 0 := by rw [← sum_mul,hu,zero_mul]

theorem cauchy_projection (w v : Fin n → ℤ) (k : Fin n) (r : ℤ) (hr : 0 < r)
    (hp : ∑ l, w l * v l = 0) (hv : ∑ l, v l ^ 2 = r * v k) :
    r * w k ^ 2 ≤ (r - v k) * ∑ l, w l ^ 2 := by
  let z (l : Fin n) := (if k = l then r else 0) - v l
  have dot : ∑ l, w l * z l = w k * r := by
    simp [z,mul_sub,sum_sub_distrib,mul_ite,hp]
  have normz : ∑ l, z l ^ 2 = r * (r - v k) := by
    have eq (l : Fin n) : z l ^ 2 = (if k = l then r^2 - 2*r*v l else 0) + v l ^ 2 := by
      unfold z
      split <;> ring
    simp_rw [eq]
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ k), hv]
    ring
  have cs := sum_mul_sq_le_sq_mul_sq univ w z
  rw [dot,normz] at cs
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem projection (h : Normal A) (hn : 2 ≤ n) (hs : energy A < 8 * (n:ℤ))
    (i k : Fin n) :
    ((regular Aᵀ).card:ℤ) * (n-1:ℤ) * err A i k ^ 2 ≤
      (((defects Aᵀ:ℤ)-1) * (regular Aᵀ).card + (∑ j ∈ regular Aᵀ, A k j) ^ 2) *
      ∑ l, err A i l ^ 2 := by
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
  have cp := cauchy_projection (err A i) v k _ hr (perpendicular h hs i u hu) hv
  rw [vk] at cp
  have ar : g * (n-1:ℤ) - (g^2-a^2) = ((defects Aᵀ:ℤ)-1) * g + a^2 := by
    unfold g S
    rw [card_reg]
    ring
  rw [ar] at cp
  exact cp

def scaleFactor (n b : ℕ) : ℤ := ((n:ℤ)-b) * (n-1:ℤ)
def allowance (n b K : ℕ) : ℤ := ((b:ℤ)-1) * (n-b:ℤ) + ((K:ℤ)+b)^2

theorem some_bad (hp : 0 < energy A) : 0 < defects A := by
  by_contra! hz
  have hcard := card_bad A
  have empty : univ \ regular A = ∅ := card_eq_zero.mp (by omega)
  have ha (i : Fin n) : i ∈ regular A := by
    by_contra hn
    have hu : i ∈ univ \ regular A := mem_sdiff.mpr ⟨mem_univ _,hn⟩
    simp [empty] at hu
  have hh (i : Fin n) : mass A i = 0 := (mem_filter.mp (ha i)).2
  simp [energy,hh] at hp

theorem factor_nonneg (hn : 2 ≤ n) (h : Normal A) (hs : energy A < 8 * (n:ℤ)) :
    0 < scaleFactor n (defects Aᵀ) := by
  have he := defect_floor h.swap
  rw [energy_eq h.sign] at he
  exact mul_pos (by omega) (by omega)

theorem allowance_nonneg (h : Normal A) (hp : 0 < energy A) (K : ℕ) :
    0 ≤ allowance n (defects Aᵀ) K := by
  have hh := some_bad ((energy_eq h.sign).symm ▸ hp : 0 < energy Aᵀ)
  have hg := card_reg Aᵀ
  exact add_nonneg (mul_nonneg (by omega) (by omega)) (sq_nonneg _)

theorem row_project (h : Normal A) (hn : 2 ≤ n) (hs : energy A < 8 * (n:ℤ))
    {K : ℕ} (hK : 2 * (n:ℤ) - 1 + energy A < ((K:ℤ)+1)^2) (i k : Fin n) :
    scaleFactor n (defects Aᵀ) * err A i k ^ 2 ≤
      allowance n (defects Aᵀ) K * ∑ l, err A i l ^ 2 := by
  have cp := projection h hn hs i k
  rw [card_reg] at cp
  have b := pow_le_pow_left₀ (abs_nonneg _) (good_cap h hK k) 2
  rw [sq_abs] at b
  exact cp.trans (mul_le_mul_of_nonneg_right (add_le_add_right b _) (by positivity))

theorem many_rows (h : Normal A) (hn : 2 ≤ n) (hp : 0 < energy A)
    (hs : energy A < 8 * (n:ℤ)) {K : ℕ} (hK : 2 * (n:ℤ) - 1 + energy A < ((K:ℤ)+1)^2) :
    8 * (defects A:ℤ) * scaleFactor n (defects Aᵀ) ≤
      allowance n (defects Aᵀ) K * energy A := by
  let P := allowance n (defects Aᵀ) K
  let r := scaleFactor n (defects Aᵀ)
  have hr : 0 < r := factor_nonneg hn h hs
  have hP : 0 ≤ P := allowance_nonneg h hp K
  have each (i : Fin n) (hi : i ∉ regular A) : 8*r ≤ P * mass A i := by
    obtain ⟨k,hk⟩ := bad_entry h hi
    have a : r * 16 ≤ P * (2 * mass A i) :=
      (mul_le_mul_of_nonneg_left hk hr.le).trans
        ((row_project h hn hs hK i k).trans (mul_le_mul_of_nonneg_left (weights h i) hP))
    linarith
  calc
    _ = ∑ _i ∈ univ \ regular A, 8*r := by
      rw [sum_const,card_bad,nsmul_eq_mul]
      unfold r
      ring
    _ ≤ ∑ i ∈ univ \ regular A, P * mass A i :=
      sum_le_sum fun i hi => each i (mem_sdiff.mp hi).2
    _ ≤ ∑ i, P * mass A i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg hP (mass_nn h i))
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem sparse_rows (h : Normal A) (hn : 2 ≤ n) (hp : 0 < energy A)
    (hs : energy A < 8 * (n:ℤ)) {K : ℕ} (hK : 2 * (n:ℤ) - 1 + energy A < ((K:ℤ)+1)^2) :
    scaleFactor n (defects Aᵀ) ≤ (defects A:ℤ) * allowance n (defects Aᵀ) K := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ((card_bad A).symm ▸ some_bad hp :
    0 < (univ \ regular A).card)
  obtain ⟨k,hk⟩ := bad_entry h (mem_sdiff.mp hi).2
  let E := ∑ j, err A i j ^ 2
  have hE : 0 < E := (by decide : (0:ℤ)<16).trans_le (hk.trans
    (single_le_sum (f:=fun j => err A i j ^ 2) (s:=univ) (fun _ _ => sq_nonneg _) (mem_univ k)))
  have erase : ∑ j ∈ univ \ regular A, err A i j ^ 2 = E := by
    apply sum_subset (subset_univ _)
    intro j hj hn'
    have hg : j ∈ regular A := by
      by_contra hx; exact hn' (mem_sdiff.mpr ⟨hj,hx⟩)
    rw [err_comm, (regular_iff h j).mp hg i]
    decide
  apply le_of_mul_le_mul_right _ hE
  calc
    _ = ∑ j ∈ univ \ regular A, scaleFactor n (defects Aᵀ) * err A i j ^ 2 := by
      rw [← Finset.mul_sum,erase]
    _ ≤ ∑ _j ∈ univ \ regular A, allowance n (defects Aᵀ) K * E :=
      sum_le_sum (fun j _ => row_project h hn hs hK i j)
    _ = _ := by rw [sum_const,card_bad,nsmul_eq_mul,mul_assoc]

end LeapsInBounds.Proofs.HadamardGap
