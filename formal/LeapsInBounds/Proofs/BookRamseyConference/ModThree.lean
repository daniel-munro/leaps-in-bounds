import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A mod-3 obstruction for symmetric conference matrices

There is no symmetric integer matrix `C` of order `2r`, `r` odd, with `C² = v I`, `3 ∣ v` and `9 ∤ v`
(`f18`). This is a special case of the sum-of-two-squares condition for conference matrices, with a
short proof over `ZMod 3`.

Let `L = C mod 3`. Then `L² = 0` and `Lᵀ = L`, so the image of `L` is totally isotropic for the dot
product. A vector in the kernel of `L` lifts to an integer vector `z` with `C z = 3 w` and
`C w = (v/3) z`. Since `v/3` is a unit mod 3, the image equals the kernel and has dimension `r`.
For odd `r` the dot product on `(ZMod 3)^(2r)` has no totally isotropic subspace of dimension `r`
(`no_lagrangian`). Extend a basis of such a subspace to a basis of the whole space. The Gram matrix
is `[0 B; Bᵀ H]`, with determinant `(-1)^r (det B)²`. It is also a nonzero square, which is `1` in
`ZMod 3`. So `(det B)² = -1`, which has no solution in `ZMod 3`.
-/

namespace LeapsInBounds.Proofs.BookRamseyConference

open Matrix

/-- A nonzero square in `ZMod 3` is `1`. -/
theorem zmod3_sq_of_ne_zero (x : ZMod 3) (hx : x ≠ 0) : x ^ 2 = 1 := by
  revert x; decide

/-- `-1` is not a square in `ZMod 3`. -/
theorem zmod3_sq_ne_neg_one (x : ZMod 3) : x ^ 2 ≠ -1 := by
  revert x; decide

/-- The block swap `[0 1; 1 0]` has determinant `(-1)^r` over `ZMod 3`. -/
theorem det_swap (r : ℕ) :
    (fromBlocks 0 1 1 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod 3)).det = (-1) ^ r := by
  have hX : (fromBlocks 1 1 1 (-1) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod 3)).det = 1 := by
    rw [det_fromBlocks_one₁₁]
    have h : (-1 - 1 * 1 : Matrix (Fin r) (Fin r) (ZMod 3)) = 1 := by
      ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]; decide
    rw [h, det_one]
  have hJX : ((fromBlocks 0 1 1 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod 3)) *
      fromBlocks 1 1 1 (-1)).det = (-1) ^ r := by
    rw [fromBlocks_multiply]
    simp only [zero_mul, one_mul, zero_add, add_zero]
    rw [det_fromBlocks_one₁₁]
    have h : (1 - 1 * (-1) : Matrix (Fin r) (Fin r) (ZMod 3)) = -1 := by
      ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]; decide
    rw [h, det_neg, det_one, Fintype.card_fin, mul_one]
  rwa [det_mul, hX, mul_one] at hJX

/-- For odd `r`, the dot product on `(ZMod 3)^(2r)` has no totally
isotropic subspace of dimension `r`. -/
theorem no_lagrangian {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : Odd r)
    (hcard : Fintype.card ι = 2 * r) (W : Submodule (ZMod 3) (ι → ZMod 3))
    (hW : Module.finrank (ZMod 3) W = r)
    (iso : ∀ x ∈ W, ∀ y ∈ W, x ⬝ᵥ y = 0) : False := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  have hUr : Module.finrank (ZMod 3) U = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hU
    rw [Module.finrank_fintype_fun_eq_card, hcard, hW] at h
    omega
  let bW := Module.finBasisOfFinrankEq (ZMod 3) W hW
  let bU := Module.finBasisOfFinrankEq (ZMod 3) U hUr
  let b : Module.Basis (Fin r ⊕ Fin r) (ZMod 3) (ι → ZMod 3) :=
    (bW.prod bU).map (Submodule.prodEquivOfIsCompl W U hU)
  have hb : ∀ i, b (Sum.inl i) = (bW i : ι → ZMod 3) := by
    intro i
    simp [b, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl']
  let e : ι ≃ Fin r ⊕ Fin r := Fintype.equivOfCardEq (by simp [hcard, two_mul])
  -- `P` is the matrix of the basis `b`, with rows indexed through `e`.
  let P : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod 3) := fun k j => b j (e.symm k)
  have hP : P.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv0
    have hsum : ∑ j, v j • b j = 0 := by
      ext x
      have h := congrFun hv (e x)
      simp only [P, mulVec, dotProduct, Equiv.symm_apply_apply, Pi.zero_apply] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent v hsum)
  let G := Pᵀ * P
  have hG : ∀ j l, G j l = b j ⬝ᵥ b l := by
    intro j l
    simp only [G, P, dotProduct]
    exact Equiv.sum_comp e.symm (fun x => b j x * b l x)
  have hdetG : G.det = 1 := by
    rw [det_mul, det_transpose, ← pow_two]
    exact zmod3_sq_of_ne_zero _ hP
  let B : Matrix (Fin r) (Fin r) (ZMod 3) := G.toBlocks₁₂
  let H : Matrix (Fin r) (Fin r) (ZMod 3) := G.toBlocks₂₂
  have hblocks : G = fromBlocks 0 B Bᵀ H := by
    ext j l
    rcases j with i | i <;> rcases l with k | k
    · have h := iso _ (bW i).2 _ (bW k).2
      rw [← hb, ← hb, ← hG] at h
      simpa using h
    · rfl
    · rw [fromBlocks_apply₂₁, transpose_apply]
      change G (Sum.inr i) (Sum.inl k) = G (Sum.inl k) (Sum.inr i)
      rw [hG, hG, dotProduct_comm]
    · rfl
  have hfac : (fromBlocks 0 B Bᵀ H : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod 3)) =
      fromBlocks B 0 H Bᵀ * fromBlocks 0 1 1 0 := by
    rw [fromBlocks_multiply]
    simp only [mul_zero, mul_one, add_zero, zero_add]
  have hdet : G.det = B.det ^ 2 * (-1) ^ r := by
    rw [hblocks, hfac, det_mul, det_fromBlocks_zero₁₂, det_transpose, det_swap]
    ring
  rw [hdetG, hr.neg_one_pow] at hdet
  exact zmod3_sq_ne_neg_one B.det (by linear_combination hdet)

/-- There is no symmetric integer matrix `C` of order `2r`, `r` odd, with `C * C = v • 1`, `3 ∣ v`
and `¬ 9 ∣ v`. -/
theorem f18 {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : Odd r)
    (hcard : Fintype.card ι = 2 * r) (C : Matrix ι ι ℤ) (hsym : Cᵀ = C) (v : ℤ)
    (hsq : C * C = v • (1 : Matrix ι ι ℤ)) (h3 : 3 ∣ v) (h9 : ¬ 9 ∣ v) : False := by
  obtain ⟨u, rfl⟩ := h3
  let φ := Int.castRingHom (ZMod 3)
  have h30 : φ 3 = 0 := by
    change ((3 : ℤ) : ZMod 3) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd 3 3).mpr (by norm_num)
  have hu : φ u ≠ 0 := by
    intro h
    change ((u : ℤ) : ZMod 3) = 0 at h
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp h
    exact h9 ⟨t, by rw [ht]; push_cast; ring⟩
  let L : Matrix ι ι (ZMod 3) := C.map φ
  have hLsym : Lᵀ = L := by
    change (C.map φ)ᵀ = C.map φ
    rw [← transpose_map, hsym]
  have hLL : L * L = 0 := by
    change C.map φ * C.map φ = 0
    rw [← Matrix.map_mul, hsq]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, h30, zero_mul,
      zero_mul]
    rfl
  let f := Matrix.toLin' L
  -- The image of `L` is totally isotropic.
  have iso : ∀ x ∈ LinearMap.range f, ∀ y ∈ LinearMap.range f, x ⬝ᵥ y = 0 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    simp only [f, Matrix.toLin'_apply]
    rw [dotProduct_mulVec, ← vecMul_transpose, hLsym, vecMul_vecMul, hLL, vecMul_zero,
      zero_dotProduct]
  -- The image of `L` equals its kernel.
  have hrk : LinearMap.range f = LinearMap.ker f := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      simp only [LinearMap.mem_ker, f, Matrix.toLin'_apply, mulVec_mulVec, hLL, zero_mulVec]
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
      let z : ι → ℤ := fun i => ((x i).val : ℤ)
      have hz : φ ∘ z = x := by funext i; simp [z, φ]
      have hdiv : ∀ i, (3 : ℤ) ∣ (C *ᵥ z) i := by
        intro i
        have h := RingHom.map_mulVec φ C z i
        rw [hz] at h
        change φ ((C *ᵥ z) i) = (L *ᵥ x) i at h
        rw [hx, Pi.zero_apply] at h
        change (((C *ᵥ z) i : ℤ) : ZMod 3) = 0 at h
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h
      let w : ι → ℤ := fun i => (C *ᵥ z) i / 3
      have h3w : (3 : ℤ) • w = C *ᵥ z := by
        funext i; simp [w, Int.mul_ediv_cancel' (hdiv i)]
      have e : (3 : ℤ) • (C *ᵥ w) = (3 * u) • z := by
        rw [← mulVec_smul, h3w, mulVec_mulVec, hsq, smul_mulVec, one_mulVec]
      have hCw : ∀ i, (C *ᵥ w) i = u * z i := by
        intro i
        have h := congrFun e i
        simp only [Pi.smul_apply, smul_eq_mul] at h
        exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by rw [h]; ring)
      have hLw : L *ᵥ (φ ∘ w) = φ u • x := by
        funext i
        rw [← hz]
        change (C.map φ *ᵥ (φ ∘ w)) i = φ u * φ (z i)
        rw [← RingHom.map_mulVec, hCw, map_mul]
      refine ⟨(φ u)⁻¹ • (φ ∘ w), ?_⟩
      simp only [f, Matrix.toLin'_apply]
      rw [mulVec_smul, hLw, smul_smul, inv_mul_cancel₀ hu, one_smul]
  have hW : Module.finrank (ZMod 3) (LinearMap.range f) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [← hrk, Module.finrank_fintype_fun_eq_card, hcard] at h
    omega
  exact no_lagrangian hr hcard (LinearMap.range f) hW iso

end LeapsInBounds.Proofs.BookRamseyConference
