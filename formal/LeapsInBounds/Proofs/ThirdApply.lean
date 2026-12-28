module
public import LeapsInBounds.Proofs.ThirdNat
public import LeapsInBounds.Proofs.HadamardGapSwitch

/-!
Application to sign matrices in orders 3 modulo 4. The sign switching
and inner-product congruence come from the earlier energy argument. After
switching, the Gram determinant is the same integer square as before.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n W U : ℕ} {A : Matrix I I ℝ}

theorem reduced (hn : 23 ≤ n) (hw : W ≤ U) (hc : checked n W U = true)
    (hd : Fintype.card I = n) (h : Pattern (n:ℝ) A) :
    A.det ≤ (W:ℝ) ∨ A.det = (U:ℝ) := by
  have hn' : (23:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨L,hL,hs,he⟩ := list_formula (by linarith : (3:ℝ) < n) hd h
  rw [he]
  rcases list_control (by omega) (by linarith : 0 < (n:ℝ)-3)
      (checked_sound hn hw hc) hL hs with h1|h1
  · exact Or.inl h1
  · exact Or.inr h1.1

theorem alternative (hn : 23 ≤ n) (hw : W ≤ U) (hc : checked n W U = true)
    (hd : Fintype.card I = n) {S : Set ℝ} (hs : 3 ∈ S) (hf : S.Finite)
    (ha : Good n S A) :
    A.det ≤ (W:ℝ) ∨ A.det = (U:ℝ) ∨
      ((n:ℝ)^3+8)*A.det ≤ (n:ℝ)^3*U := by
  have hn' : (23:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (Fintype.card I:ℝ) = n := by rw [hd]
  by_cases he : Boost n S I A.det
  · obtain ⟨B,hb,hb'⟩ := he
    obtain ⟨C,hC,hbc⟩ := max_pattern hn' hs hd' hf hb
    have hcu : C.det ≤ (U:ℝ) := by
      rcases reduced hn hw hc hd hC with h1|h1
      · exact h1.trans (by exact_mod_cast hw)
      · exact h1.le
    exact Or.inr (Or.inr (hb'.trans (mul_le_mul_of_nonneg_left (hbc.trans hcu) (by positivity))))
  · exact (reduced hn hw hc hd (pattern_of_no_boost hn' hs hd' ha he)).imp_right Or.inl

open HadamardGap LeapsInBounds.HadamardMaxdet

theorem phase_prod (M : Mat n) : (∏ i,phase M i)^2 = 1 := by
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  rcases phase_sign M i with e|e <;> rw [e] <;> decide

theorem phase_square (M : Mat n) : (switched M).det^2 = M.det^2 := by
  have he : switched M = Matrix.diagonal (phase M) * M * Matrix.diagonal (phase Mᵀ) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  rw [he, det_mul, det_mul, det_diagonal, det_diagonal, mul_pow, mul_pow, phase_prod,
    phase_prod, one_mul,mul_one]

theorem phase_three (hm : n%4 = 3) {M : Mat n} (hs : IsSignMatrix M) (i j : Fin n) :
    allowed (corr (switched M) i j) := by
  have odd (k : Fin n) : total M k % 2 = 1 := by
    have h := congruence hs k k
    rw [HadamardGap.diagonal hs] at h
    omega
  have hi := odd i
  have hj := odd j
  have e := congruence hs i j
  have eq : corr (switched M) i j % 4 = 3 := by
    rw [switch_corr]
    unfold phase
    split_ifs <;> simp only [neg_mul,mul_neg,one_mul,neg_neg] <;> omega
  unfold allowed
  norm_cast
  omega

theorem check_order (hn : 23 ≤ n) (hw : W ≤ U) (hc : checked n W U = true)
    (hm : n%4=3) {M : Mat n} (hs : IsSignMatrix M) :
    M.det^2 ≤ (W:ℤ) ∨ M.det^2 = (U:ℤ) ∨
      ((n:ℤ)^3+8)*M.det^2 ≤ (n:ℤ)^3*U := by
  by_cases hz : M.det = 0
  · left
    simp [hz]
  let B := (switched M).map (Int.cast : ℤ → ℝ)
  let A := B * Bᵀ
  have he : A.det = ((M.det^2:ℤ):ℝ) := by
    have em : B.det = ((switched M).det:ℝ) := by
      simpa [B] using ((Int.castRingHom ℝ).map_det (switched M)).symm
    rw [← phase_square M, Int.cast_pow, sq]
    exact (det_mul B Bᵀ).trans (by rw [det_transpose,em])
  have hp : A.PosSemidef := by simpa [A] using posSemidef_self_mul_conjTranspose B
  have ent (i j : Fin n) : A i j = (corr (switched M) i j : ℝ) := by
    simp [A,B,corr,Matrix.mul_apply]
  let S := insert (3:ℝ) (Set.range fun z : Fin n × Fin n => A z.1 z.2)
  have hf : S.Finite := (Set.finite_range _).insert _
  have hg : Good n S A := by
    refine ⟨hp.posDef_iff_det_ne_zero.mpr ?_, ?_, ?_⟩
    · rw [he]
      exact_mod_cast (pow_ne_zero 2 hz)
    · intro i
      rw [ent,HadamardGap.diagonal (switch_sign hs)]
      simp
    · intro i j _
      refine ⟨Set.mem_insert_of_mem _ ⟨(i,j),rfl⟩,?_⟩
      rw [ent]
      exact phase_three hm hs i j
  have res := alternative hn hw hc (Fintype.card_fin n) (Set.mem_insert _ _) hf hg
  rw [he] at res
  exact_mod_cast res

end LeapsInBounds.Proofs.Third
