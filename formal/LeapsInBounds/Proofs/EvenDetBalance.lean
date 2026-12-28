module
public import LeapsInBounds.Proofs.EvenDetPairs
public import Mathlib.Basic.Real.Basic
import all LeapsInBounds.Proofs.HadamardMaxdetUpper

/-!
# Strict estimate for parity classes of unequal sizes

Specialized from pinetail-a's proof of `ehlich_wojtas_upperBound` in
`HadamardMaxdetUpper`. The only modification to the determinant
estimate is to keep the loss of (p-q)² when p and q differ.
-/
namespace LeapsInBounds.Proofs.EvenDet
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
open LeapsInBounds.Proofs.HadamardMaxdetUpper
open scoped MatrixOrder
set_option maxHeartbeats 2300000

public theorem force_split {n : ℕ} (hn : 6 ≤ n) (hmod : n % 4 = 2)
    (M : Mat n) (hM : IsSignMatrix M)
    (big : 4*(n:ℝ)*((n:ℝ)-2)^(n-1) < (M.det:ℝ)^2) :
    ∃ s, Split M s := by
  -- Partition rows of M by parity of the count of `-1` entries
  let negCount : Fin n → ℕ := fun i => (Finset.univ.filter (fun k : Fin n => M i k = -1)).card
  let Aset : Finset (Fin n) := Finset.univ.filter (fun i => negCount i % 2 = 0)
  let Bset : Finset (Fin n) := Finset.univ.filter (fun i => negCount i % 2 = 1)
  have hdisj : Disjoint Aset Bset := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1; omega
  have hunion : Aset ∪ Bset = Finset.univ := by
    ext i
    simp only [Aset, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  set p := Aset.card
  set q := Bset.card
  have hpq : p + q = n := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  -- Same-parity rows have Gram entry ≡ 2 (mod 4), hence |G i j| ≥ 2
  have hsame_ge2 : ∀ i j : Fin n, negCount i % 2 = negCount j % 2 →
      (2 : ℝ) ≤ |gramReal M i j| := by
    intro i j hpar
    rw [gramReal_apply]
    set s : ℤ := ∑ k : Fin n, M i k * M j k
    have hmod4 := sign_row_dot_mod4 M hM i j
    have hs_mod : s % 4 = 2 := by
      change s % 4 = ((n : ℤ) - 2 * (negCount i : ℤ) - 2 * (negCount j : ℤ)) % 4 at hmod4
      rw [hmod4]
      have hni : (negCount i : ℤ) % 2 = (negCount j : ℤ) % 2 := by exact_mod_cast hpar
      have hn4 : (n : ℤ) % 4 = 2 := by exact_mod_cast hmod
      omega
    have h2 : (2 : ℤ) ≤ |s| := by
      rcases le_or_gt 0 s with hs | hs
      · rw [abs_of_nonneg hs]; omega
      · rw [abs_of_neg hs]; omega
    exact_mod_cast h2
  have finish (all : ∀ i j, negCount i % 2 = negCount j % 2) : False := by
    have h := posSemidef_det_le_of_diag_offdiag (by omega) (gramReal M) (gramReal_posSemidef M)
      (n : ℝ) 2 (by norm_num) (by exact_mod_cast (show 2 < n by omega))
      (gramReal_diag hM) (fun i j _ => hsame_ge2 i j (all i j))
    have e : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; simp
    have h6 : (6:ℝ) ≤ n := by exact_mod_cast hn
    apply (not_le.mpr big)
    rw [← gramReal_det]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _))
  by_cases hp0 : p = 0
  · have hpar_all : ∀ i j : Fin n, negCount i % 2 = negCount j % 2 := by
      have hA_empty : Aset = ∅ := Finset.card_eq_zero.mp hp0
      have hB_all : ∀ i : Fin n, negCount i % 2 = 1 := by
        intro i
        have hi : i ∉ Aset := by rw [hA_empty]; simp
        simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        omega
      intro i j; rw [hB_all i, hB_all j]
    exact False.elim (finish hpar_all)
  by_cases hq0 : q = 0
  · have hpar_all : ∀ i j : Fin n, negCount i % 2 = negCount j % 2 := by
      have hB_empty : Bset = ∅ := Finset.card_eq_zero.mp hq0
      have hA_all : ∀ i : Fin n, negCount i % 2 = 0 := by
        intro i
        have hi : i ∉ Bset := by rw [hB_empty]; simp
        simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        omega
      intro i j; rw [hA_all i, hA_all j]
    exact False.elim (finish hpar_all)
  by_cases hbal : p = q
  · refine ⟨Aset,hM,show 2*p = n by omega,?_⟩
    intro i j
    have a : i ∈ Aset ↔ negCount i % 2 = 0 := by simp [Aset]
    have b : j ∈ Aset ↔ negCount j % 2 = 0 := by simp [Aset]
    have eq : corr M i j % 4 = ((n:ℤ)-2*(negCount i:ℤ)-2*(negCount j:ℤ)) % 4 :=
      sign_row_dot_mod4 M hM i j
    have h4 : (n:ℤ) % 4 = 2 := by exact_mod_cast hmod
    by_cases diag : i = j
    · subst j
      have c : i ∈ club Aset i := by by_cases u : i ∈ Aset <;> simp [club,u]
      rw [R,ite_eq_left rfl,HadamardGap.diagonal hM,ite_eq_left c]
      omega
    rw [R,ite_eq_right diag,sub_zero,eq]
    have ia : i ∈ Aset ↔ (negCount i:ℤ) % 2 = 0 := by rw [a]; omega
    have jb : j ∈ Aset ↔ (negCount j:ℤ) % 2 = 0 := by rw [b]; omega
    have reduce (u v : ℤ) :
        ((n:ℤ)-2*u-2*v)%4 = (2-2*(u%2)-2*(v%2))%4 := by
      have eqv : (n:ℤ)-2*u-2*v =
          (2-2*(u%2)-2*(v%2)) + 4*((n:ℤ)/4-u/2-v/2) := by omega
      rw [eqv,Int.add_mul_emod_self_left]
    rw [reduce]
    by_cases hi : i ∈ Aset
    · rw [ia.mp hi]
      by_cases hj : j ∈ Aset
      · rw [jb.mp hj]
        simp [club,hi,hj]
      · have e : (negCount j:ℤ) % 2 = 1 := by have := mt jb.mpr hj; omega
        rw [e]
        simp [club,hi,hj]
    · have e : (negCount i:ℤ) % 2 = 1 := by have := mt ia.mpr hi; omega
      rw [e]
      by_cases hj : j ∈ Aset
      · rw [jb.mp hj]
        simp [club,hi,hj]
      · have g : (negCount j:ℤ) % 2 = 1 := by have := mt jb.mpr hj; omega
        rw [g]
        norm_num [club,hi,hj]
  exfalso
  apply (not_le.mpr big)
  rw [← gramReal_det]
  -- Main case: both p ≥ 1 and q ≥ 1
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  let eA : Fin p ≃ {i : Fin n // i ∈ Aset} := (Fintype.equivFinOfCardEq (by simp [p])).symm
  let eB : Fin q ≃ {i : Fin n // i ∈ Bset} := (Fintype.equivFinOfCardEq (by simp [q])).symm
  let eSum : Fin p ⊕ Fin q ≃ Fin n :=
    { toFun := Sum.elim (fun i => (eA i).1) (fun j => (eB j).1)
      invFun := fun k =>
        if hk : k ∈ Aset then Sum.inl (eA.symm ⟨k, hk⟩)
        else Sum.inr (eB.symm ⟨k, by
          have : k ∈ Aset ∪ Bset := by rw [hunion]; exact Finset.mem_univ k
          exact (Finset.mem_union.mp this).resolve_left hk⟩)
      left_inv := by
        rintro (i | j)
        · simp [(eA i).2]
        · have hjB : (eB j).1 ∈ Bset := (eB j).2
          have hjA : (eB j).1 ∉ Aset := Finset.disjoint_right.mp hdisj hjB
          simp [hjA]
      right_inv := by
        intro k
        by_cases hk : k ∈ Aset <;> simp [hk] }
  let Gsub : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := (gramReal M).submatrix eSum eSum
  have hGsub_det : Gsub.det = (gramReal M).det := Matrix.det_submatrix_equiv_self eSum (gramReal M)
  have hGsub_psd : Gsub.PosSemidef := (gramReal_posSemidef M).submatrix eSum
  let GAA : Matrix (Fin p) (Fin p) ℝ := (gramReal M).submatrix (fun i => (eA i).1) (fun i => (eA i).1)
  let GAB : Matrix (Fin p) (Fin q) ℝ := (gramReal M).submatrix (fun i => (eA i).1) (fun j => (eB j).1)
  let GBB : Matrix (Fin q) (Fin q) ℝ := (gramReal M).submatrix (fun j => (eB j).1) (fun j => (eB j).1)
  have hGsub_eq : Gsub = Matrix.fromBlocks GAA GAB GABᵀ GBB := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp only [Gsub, GAB, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
        Matrix.submatrix_apply, eSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
      have hH := (gramReal_posSemidef M).isHermitian
      have := congr_fun (congr_fun hH ((eB i).1)) ((eA j).1)
      simpa [Matrix.conjTranspose_apply] using this.symm
    · rfl
  rw [← hGsub_det, hGsub_eq]
  rw [hGsub_eq] at hGsub_psd
  have hfisch := fischer_inequality GAA GAB GBB hGsub_psd
  have hGAA_psd : GAA.PosSemidef := by
    have h := hGsub_psd.submatrix (Sum.inl : Fin p → Fin p ⊕ Fin q)
    have heq : (Matrix.fromBlocks GAA GAB GABᵀ GBB).submatrix Sum.inl Sum.inl = GAA := by ext i j; rfl
    rwa [heq] at h
  have hGBB_psd : GBB.PosSemidef := by
    have h := hGsub_psd.submatrix (Sum.inr : Fin q → Fin p ⊕ Fin q)
    have heq : (Matrix.fromBlocks GAA GAB GABᵀ GBB).submatrix Sum.inr Sum.inr = GBB := by ext i j; rfl
    rwa [heq] at h
  have hGAA_det : GAA.det ≤ ((n : ℝ) + ((p - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ^ (p - 1) := by
    apply posSemidef_det_le_of_diag_offdiag hp1 GAA hGAA_psd (n : ℝ) 2 (by norm_num)
      (by exact_mod_cast (show 2 < n by omega))
    · intro i; exact gramReal_diag hM (eA i).1
    · intro i j _
      have hi : negCount (eA i).1 % 2 = 0 := (Finset.mem_filter.mp (eA i).2).2
      have hj : negCount (eA j).1 % 2 = 0 := (Finset.mem_filter.mp (eA j).2).2
      exact hsame_ge2 (eA i).1 (eA j).1 (hi.trans hj.symm)
  have hGBB_det : GBB.det ≤ ((n : ℝ) + ((q - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ^ (q - 1) := by
    apply posSemidef_det_le_of_diag_offdiag hq1 GBB hGBB_psd (n : ℝ) 2 (by norm_num)
      (by exact_mod_cast (show 2 < n by omega))
    · intro i; exact gramReal_diag hM (eB i).1
    · intro i j _
      have hi : negCount (eB i).1 % 2 = 1 := (Finset.mem_filter.mp (eB i).2).2
      have hj : negCount (eB j).1 % 2 = 1 := (Finset.mem_filter.mp (eB j).2).2
      exact hsame_ge2 (eB i).1 (eB j).1 (hi.trans hj.symm)
  have hquad : ((n : ℝ) + ((p - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) + ((q - 1 : ℕ) : ℝ) * 2) ≤
      4*(n:ℝ)*(n-2) := by
    have hp_c : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1]; simp
    have hq_c : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq1]; simp
    have hpq_c : (p : ℝ) + (q : ℝ) = n := by exact_mod_cast hpq
    have gap : (p:ℝ)+2 ≤ q ∨ (q:ℝ)+2 ≤ p := by
      exact_mod_cast (show p+2 ≤ q ∨ q+2 ≤ p by omega)
    rw [hp_c,hq_c,← hpq_c]
    rcases gap with g | g <;> nlinarith
  have hGAA_nn : 0 ≤ GAA.det := hGAA_psd.det_nonneg
  have hGBB_nn : 0 ≤ GBB.det := hGBB_psd.det_nonneg
  calc (Matrix.fromBlocks GAA GAB GABᵀ GBB).det
      ≤ GAA.det * GBB.det := hfisch
    _ ≤ (((n : ℝ) + ((p - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ^ (p - 1)) *
        (((n : ℝ) + ((q - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ^ (q - 1)) :=
          mul_le_mul hGAA_det hGBB_det hGBB_nn (hGAA_nn.trans hGAA_det)
    _ = (((n:ℝ)+((p-1:ℕ):ℝ)*2)*((n:ℝ)+((q-1:ℕ):ℝ)*2)) *
        ((n:ℝ)-2)^(n-2) := by
      rw [show n-2 = (p-1)+(q-1) by omega, pow_add]
      ring
    _ ≤ 4*(n:ℝ)*(n-2)*((n:ℝ)-2)^(n-2) :=
      mul_le_mul_of_nonneg_right hquad (pow_nonneg (by
        have t : (6:ℝ) ≤ n := by exact_mod_cast hn
        linarith) _)
    _ = 4*(n:ℝ)*((n:ℝ)-2)^(n-1) := by
      rw [show n-1 = n-2+1 by omega,pow_succ]
      ring

end LeapsInBounds.Proofs.EvenDet
