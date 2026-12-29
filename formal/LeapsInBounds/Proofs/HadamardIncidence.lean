module
public import LeapsInBounds.Proofs.HadamardGapCertificate

/-!
# Incidence constraints for the two Gram matrices

We use the switched matrices, excess and projection of HadamardGap.
Each positive row cost is an integer multiple of eight. In a matrix of low
excess a row of cost eight cannot meet another such row on a nonzero error.
We combine the resulting incidence count with a local projection estimate.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardIncidence
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 1600000
variable {n : ℕ} {A : Mat n}

theorem mass_step (h : Normal A) (i : Fin n) : 8 ∣ mass A i :=
  Finset.dvd_sum fun j _ => cost_dvd h i j

theorem cost_floor (h : Normal A) {i k : Fin n} (e : err A i k ≠ 0) :
    8 ≤ cost A i k := by
  have a := (charges (h.row i k)).2.1
  have b := (charges (h.row i k)).2.2 e
  unfold cost
  omega

theorem leaf (h : Normal A) {i k : Fin n} (hi : mass A i = 8)
    (e : err A i k ≠ 0) :
    err A i k = -4 ∧ ∀ l, l ≠ k → err A i l = 0 := by
  have lo := cost_floor h e
  have a : cost A i k + ∑ j ∈ univ.erase k, cost A i j = 8 :=
    (add_sum_erase univ _ (mem_univ k)).trans hi
  have b : 0 ≤ ∑ j ∈ univ.erase k, cost A i j :=
    sum_nonneg fun j _ => cost_nn h i j
  constructor
  · have c : err A i k ^ 2 ≤ 16 := by
      have z := (charges (h.row i k)).2.1
      unfold cost at lo a b
      omega
    have d := (charges (h.row i k)).2.2 e
    unfold cost at a b lo
    omega
  · intro l hl
    by_contra hl'
    have hlk := cost_floor h hl'
    have le := single_le_sum (s:=univ.erase k) (f:=cost A i) (fun j _ => cost_nn h i j)
      (mem_erase.mpr ⟨hl, mem_univ l⟩)
    omega

theorem leaf_neighbor (h : Normal A) (hs : energy A < 8 * (n:ℤ))
    {i k : Fin n} (hi : mass A i = 8) (e : err A i k ≠ 0)
    {u v : Fin n} (hu : u ∈ regular Aᵀ) (hv : v ∈ regular Aᵀ) :
    A k u = A k v := by
  obtain ⟨d,other⟩ := leaf h hi e
  obtain ⟨c,hc⟩ := contrast h hs i
  have f (j : Fin n) (hj : j ∈ regular Aᵀ) : -4 * A k j = c := by
    have eq := hc j hj
    rw [sum_eq_single_of_mem k (mem_univ k) (fun l _ hl => by
      rw [other l hl,zero_mul]),d] at eq
    exact eq
  have hu' := f u hu
  have hv' := f v hv
  omega

theorem no_adjacent (h : Normal A) (hs : energy A < 8 * (n:ℤ))
    (few : 2 * defects Aᵀ + 3 < n) {i k : Fin n}
    (hi : mass A i = 8) (hk : mass A k = 8) : err A i k = 0 := by
  by_contra e
  have e' : err A k i ≠ 0 := by rwa [err_comm]
  have ne : i ≠ k := by rintro rfl; exact e (err_diag h.sign i)
  have co : corr A i k = -3 := by
    rw [corr_expand, ite_eq_right ne, (leaf h hi e).1]
    decide
  obtain ⟨u,hu⟩ := regular_exists h.swap (by rw [energy_eq h.sign]; exact hs)
  have t : (∑ j ∈ regular Aᵀ, A i j * A k j) =
      ((regular Aᵀ).card:ℤ) * (A i u * A k u) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun j hj => by
      rw [leaf_neighbor h hs hi e hj hu, leaf_neighbor h hs hk e' hj hu]
  have rest : |∑ j ∈ univ \ regular Aᵀ, A i j * A k j| ≤ (defects Aᵀ:ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have one (j : Fin n) : |A i j * A k j| = 1 := by
      rcases h.sign i j with hx|hx <;> rcases h.sign k j with hy|hy <;> simp [hx,hy]
    simp [one,card_bad]
  have eq : (∑ j ∈ univ \ regular Aᵀ, A i j * A k j) +
      (∑ j ∈ regular Aᵀ, A i j * A k j) = -3 :=
    (sum_sdiff (subset_univ _)).trans co
  rw [t,card_reg] at eq
  obtain ⟨rlo,rhi⟩ := abs_le.mp rest
  rcases h.sign i u with hx|hx <;> rcases h.sign k u with hy|hy <;>
    simp only [hx,hy,mul_one,mul_neg,neg_neg] at eq <;> omega

/-- Charge every leaf to the other endpoint. A non-leaf can pay at most
its own mass. Counting gives at least 32/3 units per irregular row. -/
theorem incidence (h : Normal A) (hs : energy A < 8 * (n:ℤ))
    (few : 2 * defects Aᵀ + 3 < n) : 32 * (defects A:ℤ) ≤ 3 * energy A := by
  let L := univ.filter fun i => mass A i = 8
  let B := univ \ regular A
  have sub : L ⊆ B := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    simp [B,regular,hh]
  have leaves : (∑ i ∈ L, mass A i) ≤ ∑ i ∈ univ \ L, mass A i := by
    have part (i : Fin n) (hi : i ∈ L) :
        mass A i = ∑ k ∈ univ \ L, cost A k i := by
      rw [← sum_congr (s₁:=univ \ L) (s₂:=univ \ L) rfl (fun k _ => cost_symm A i k)]
      symm
      apply sum_subset (subset_univ _)
      intro k hk hn
      have hx : k ∈ L := by by_contra hy; exact hn (mem_sdiff.mpr ⟨hk,hy⟩)
      simp [cost,no_adjacent h hs few (mem_filter.mp hi).2 (mem_filter.mp hx).2]
    rw [sum_congr rfl part, sum_comm]
    exact sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => cost_nn h k i)
  have lsum : ∑ i ∈ L, mass A i = (L.card:ℤ) * 8 := by
    rw [sum_congr rfl (show ∀ i ∈ L, mass A i = 8 from fun i hi => (mem_filter.mp hi).2),
      sum_const,nsmul_eq_mul]
  have heavy : ((B \ L).card:ℤ) * 16 ≤ ∑ i ∈ B \ L, mass A i := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    have a := weight_floor h (mem_sdiff.mp (mem_sdiff.mp hi).1).2
    have b := mass_step h i
    have c : mass A i ≠ 8 := fun eq => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,eq⟩)
    omega
  have allB : ∑ i ∈ B, mass A i ≤ energy A :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mass_nn h i)
  have splitB := sum_sdiff (f:=mass A) sub
  have splitU := sum_sdiff (f:=mass A) (subset_univ L)
  have size := card_sdiff_add_card_eq_card sub
  have bc : B.card = defects A := card_bad A
  unfold energy at *
  omega

end LeapsInBounds.Proofs.HadamardIncidence
