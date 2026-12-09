module

public import LeapsInBounds.Proofs.BookRamseyWeighted
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.PID
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic

@[expose] public section

/-!
# The upper bound R(B₄, B₁₀) ≤ 29

The weighted red-triangle count of `BookRamseyWeighted` (the technique of tre1d's proofs of `R(B_4, B_9) ≤ 27` and
`R(B_3, B_9) ≤ 25`, leaps-in-bounds pull requests 220 and 223) reaches equality for the cell `(4, 10, 29)` with
reference degree `13`: `3132 ≤ 3132`. The equality case is rigid: every vertex has red degree `12` and every page
deficit vanishes (`regular_of_avoiding`), so the red graph is strongly regular with parameters `(29, 12, 3, 6)`:
`A^2 = 6 J - 3 A + 6 I`.

Such a graph does not exist (`srg_false`). With `M = 2 A + 3 I` one has `M^2 = 33 I + 24 J` and `M 1 = 27 · 1`, so
`N = M - (27/29) J` maps everything into the zero-sum space `W` and satisfies `N^2 = 33` there. Since `33` is not a
rational square, `N` has trace zero on `W` (`quadratic_trace_zero_and_even`), hence trace zero; but
`tr N = 3 · 29 - 27 = 60`.

The quadratic trace lemma is that of tre1d's `RationalQuadraticTrace.lean` (leaps-in-bounds pull request 334).
-/

namespace LeapsInBounds.Proofs.BookRamsey410

open scoped BigOperators
open LeapsInBounds.Proofs.BookRamseyWeighted

/-! ## The quadratic trace lemma -/

section QuadraticTrace
open Polynomial
variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- An endomorphism whose square is a nonsquare scalar has trace zero and even dimension. -/
theorem quadratic_trace_zero_and_even (T : Module.End F M) {a : F}
    (ha : ¬ IsSquare a) (hT : ∀ x, T (T x) = a • x) :
    LinearMap.trace F M T = 0 ∧ Even (Module.finrank F M) := by
  classical
  let p : F[X] := X ^ 2 - C a
  have hp : Irreducible p := irreducible_X_pow_sub_C_of_prime Nat.prime_two fun x hx =>
    ha ⟨x, by simpa [pow_two] using hx.symm⟩
  have hmonic : p.Monic := monic_X_pow_sub_C a (by decide)
  have hdegree : p.natDegree = 2 := natDegree_X_pow_sub_C a
  let K := AdjoinRoot p
  let : Fact (Irreducible p) := ⟨hp⟩
  let : Field K := inferInstanceAs (Field (AdjoinRoot p))
  let : Algebra F K := inferInstanceAs (Algebra F (AdjoinRoot p))
  let r : K := AdjoinRoot.root p
  have hr : r ^ 2 = algebraMap F K a := by
    have h := AdjoinRoot.eval₂_root p
    simpa [p, r, sub_eq_zero, ← AdjoinRoot.algebraMap_eq] using h
  have heval : aeval T p = 0 := by
    have hmul : T ^ 2 = algebraMap F (Module.End F M) a := by
      ext x
      exact hT x
    simp [p, hmul]
  have hfactor (q : F[X]) (hq : q ∈ Ideal.span {p}) : aeval T q = 0 := by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hq
    rw [map_mul, heval, zero_mul]
  let action : K →+* Module.End F M :=
    Ideal.Quotient.lift (Ideal.span {p}) (aeval T).toRingHom hfactor
  have hmk (q : F[X]) : action (AdjoinRoot.mk p q) = aeval T q := rfl
  let : Module K M := Module.compHom M action
  have hbase (s : F) (x : M) : algebraMap F K s • x = s • x := by
    change (action (algebraMap F K s)) x = s • x
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, hmk, aeval_C]
    rfl
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_smul hbase
  let : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite F K M
  have haction (x : M) : T x = r • x := by
    change T x = action (AdjoinRoot.root p) x
    rw [← AdjoinRoot.mk_X, hmk, aeval_X]
  let b : Module.Basis (Fin 2) F K := (AdjoinRoot.powerBasis' hmonic).basis.reindex
    (finCongr hdegree)
  have hb (i : Fin 2) : b i = r ^ (i : ℕ) := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  have hb0 : b 0 = 1 := by simpa using hb 0
  have hb1 : b 1 = r := by simpa using hb 1
  let c := Module.finBasis K M
  let basis := b.smulTower c
  constructor
  · rw [LinearMap.trace_eq_matrix_trace F basis, Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    rcases i with ⟨i, j⟩
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, basis, Module.Basis.smulTower_repr_mk,
      Module.Basis.smulTower_apply, haction, ← mul_smul, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    fin_cases i
    · change b.repr (r * b 0) 0 = 0
      rw [hb0, mul_one, ← hb1, Module.Basis.repr_self]
      simp
    · change b.repr (r * b 1) 1 = 0
      rw [hb1, ← pow_two, hr]
      rw [← mul_one (algebraMap F K a), ← Algebra.smul_def, ← hb0, map_smul,
        Finsupp.smul_apply, Module.Basis.repr_self]
      simp
  · rw [Module.finrank_eq_card_basis basis, Fintype.card_prod, Fintype.card_fin]
    exact even_two_mul _

end QuadraticTrace

/-! ## The equality case of the weighted count -/

/-- The one-vertex inequality with budget multiplier `9`; the slack is at least `(d - 12)^2`. -/
theorem point (d : ℤ) (hd : 0 ≤ d) :
    3 * (max 0 (13 - d) * (3 * d)) + 9 * beta 29 3 9 d + (d - 12) ^ 2 ≤
      3 * (3 * d - beta 29 3 9 d) := by
  unfold beta
  norm_num
  rcases le_or_gt 13 d with h | h
  · rw [max_eq_left (by omega)]
    nlinarith [sq_nonneg (d - 13), sq_nonneg d]
  · rw [max_eq_right (by omega)]
    interval_cases d <;> norm_num

/-- A colouring of `K_29` without a red `B_4` and a blue `B_10` is `12`-regular with all deficits zero. -/
theorem regular_of_avoiding {A : Fin 29 → Fin 29 → ℤ} (h : Avoiding 3 9 A) :
    (∀ i, deg A i = 12) ∧ ∀ i j, deficit 3 9 A i j = 0 := by
  have hU := weighted_triangle_sum h 13 3 (triangle_weight h 13 3 (by norm_num) (by norm_num))
  have hL := mul_le_mul_of_nonneg_left (triangle_lower h) (show (0 : ℤ) ≤ 3 by norm_num)
  have hB : 0 ≤ ∑ i, rowDeficit 3 9 A i :=
    Finset.sum_nonneg (fun i _ => row_deficit_nonnegative h i)
  have hG := global_deficit_sum 3 9 h.symm
  rw [hG] at hL hB
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => point (deg A i) (deg_nonneg h i))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  unfold wt at hU
  have hsq : ∑ i, (deg A i - 12) ^ 2 ≤ 0 := by linarith
  have hsq0 : ∑ i, (deg A i - 12) ^ 2 = 0 :=
    le_antisymm hsq (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hdeg : ∀ i, deg A i = 12 := by
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (deg A i - 12))).mp hsq0 i
      (Finset.mem_univ i)
    have h1 : deg A i - 12 = 0 := by
      rcases sq_eq_zero_iff.mp h0 with h2
      exact h2
    omega
  have hrow0 : ∑ i, rowDeficit 3 9 A i = 0 := by
    rw [hG]
    apply Finset.sum_eq_zero
    intro i _
    rw [hdeg i]
    unfold beta
    norm_num
  have hrow (i : Fin 29) : rowDeficit 3 9 A i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => row_deficit_nonnegative h i)).mp hrow0 i
      (Finset.mem_univ i)
  refine ⟨hdeg, fun i j => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => deficit_nonnegative h i j)).mp (hrow i) j
    (Finset.mem_univ j)

/-! ## No strongly regular graph with parameters (29, 12, 3, 6) -/

section SRG
open Matrix

/-- The zero-sum vectors. -/
def zeroSum : Submodule ℚ (Fin 29 → ℚ) where
  carrier := {x | ∑ i, x i = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [hx, mul_zero]

/-- The all-ones matrix. -/
def Jm : Matrix (Fin 29) (Fin 29) ℚ := Matrix.of (fun _ _ => 1)

theorem Jm_mulVec (x : Fin 29 → ℚ) (i : Fin 29) : (Jm *ᵥ x) i = ∑ j, x j := by
  simp [Jm, Matrix.mulVec, dotProduct]

/-- A symmetric loopless `12`-regular `0/1` matrix with `A^2 = 6 J - 3 A + 6 I` does not exist. -/
theorem srg_false {A : Fin 29 → Fin 29 → ℤ} (hsymm : ∀ i j, A i j = A j i) (hloop : ∀ i, A i i = 0)
    (hdeg : ∀ i, deg A i = 12)
    (hcom : ∀ i j, common A i j = 6 - 3 * A i j + (if i = j then 6 else 0)) : False := by
  let Aq : Matrix (Fin 29) (Fin 29) ℚ := Matrix.of (fun i j => (A i j : ℚ))
  let M : Matrix (Fin 29) (Fin 29) ℚ := (2 : ℚ) • Aq + (3 : ℚ) • (1 : Matrix (Fin 29) (Fin 29) ℚ)
  let Nq : Matrix (Fin 29) (Fin 29) ℚ := M - (27 / 29 : ℚ) • Jm
  have hdegQ (i : Fin 29) : ∑ j, (A i j : ℚ) = 12 := by
    have h := hdeg i
    unfold deg at h
    exact_mod_cast h
  have hAA : Aq * Aq = (6 : ℚ) • Jm - (3 : ℚ) • Aq + (6 : ℚ) • (1 : Matrix (Fin 29) (Fin 29) ℚ) := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℚ) (hcom i j)
    unfold common at h
    push_cast at h
    simp only [Aq, Jm, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [h]
    split_ifs <;> ring
  have hAJ : Aq * Jm = (12 : ℚ) • Jm := by
    ext i j
    simp only [Aq, Jm, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
    exact hdegQ i
  have hJA : Jm * Aq = (12 : ℚ) • Jm := by
    ext i j
    simp only [Aq, Jm, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one,
      one_mul]
    rw [← hdegQ j]
    exact Finset.sum_congr rfl (fun k _ => by rw [hsymm k j])
  have hJJ : Jm * Jm = (29 : ℚ) • Jm := by
    ext i j
    simp [Jm, Matrix.mul_apply]
  have hMM : M * M = (33 : ℚ) • (1 : Matrix (Fin 29) (Fin 29) ℚ) + (24 : ℚ) • Jm := by
    simp only [M, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hAA]
    module
  have hMJ : M * Jm = (27 : ℚ) • Jm := by
    simp only [M, add_mul, smul_mul_assoc, one_mul, hAJ]
    module
  have hJM : Jm * M = (27 : ℚ) • Jm := by
    simp only [M, mul_add, mul_smul_comm, mul_one, hJA]
    module
  have hJN : Jm * Nq = 0 := by
    simp only [Nq, mul_sub, mul_smul_comm, hJM, hJJ]
    module
  have hNN : Nq * Nq = (33 : ℚ) • (1 : Matrix (Fin 29) (Fin 29) ℚ) - (33 / 29 : ℚ) • Jm := by
    simp only [Nq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hMM, hMJ, hJM, hJJ]
    module
  have htr : Nq.trace = 60 := by
    have hA : Aq.trace = 0 := by
      simp [Matrix.trace, Aq, hloop]
    have hJ : Jm.trace = 29 := by
      simp [Matrix.trace, Jm]
    simp only [Nq, M, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hA, hJ,
      Fintype.card_fin, smul_eq_mul]
    norm_num
  let f : (Fin 29 → ℚ) →ₗ[ℚ] (Fin 29 → ℚ) := Matrix.toLin' Nq
  have hfW : ∀ x, f x ∈ zeroSum := by
    intro x
    change ∑ i, (Nq *ᵥ x) i = 0
    have h := congrFun (show Jm *ᵥ (Nq *ᵥ x) = 0 by
      rw [Matrix.mulVec_mulVec, hJN, Matrix.zero_mulVec]) 0
    rw [Jm_mulVec] at h
    exact h
  have hT (x : zeroSum) :
      (f.restrict (fun x _ => hfW x)) ((f.restrict (fun x _ => hfW x)) x) = (33 : ℚ) • x := by
    apply Subtype.ext
    change Nq *ᵥ (Nq *ᵥ x.1) = (33 : ℚ) • x.1
    have hJx : Jm *ᵥ x.1 = 0 := by
      funext i
      rw [Jm_mulVec]
      exact x.2
    rw [Matrix.mulVec_mulVec, hNN, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hJx, smul_zero, sub_zero]
  obtain ⟨h0, -⟩ := quadratic_trace_zero_and_even (f.restrict (fun x _ => hfW x))
    (by norm_num : ¬ IsSquare (33 : ℚ)) hT
  have h1 : LinearMap.trace ℚ (Fin 29 → ℚ) f = 0 :=
    (LinearMap.trace_restrict_eq_of_forall_mem zeroSum f hfW).symm.trans h0
  rw [Matrix.trace_toLin'_eq, htr] at h1
  norm_num at h1

end SRG

/-- Every red-blue colouring of the complete graph on 29 vertices contains a red four-page book or a blue
ten-page book. -/
theorem book_ramsey_4_10_upper : LeapsInBounds.BookRamsey.UpperBound 4 10 29 := by
  refine upperBound_of_no_avoiding (r := 3) (b := 9) (by norm_num) (by norm_num) ?_
  intro A h
  obtain ⟨hdeg, hdef⟩ := regular_of_avoiding h
  refine srg_false h.symm h.loopless hdeg (fun i j => ?_)
  have h0 := hdef i j
  unfold deficit at h0
  rw [hdeg i, hdeg j] at h0
  push_cast at h0
  rcases h.binary i j with hz | ho
  · by_cases hij : i = j
    · simp only [hij, ite_true] at h0 ⊢
      linarith
    · simp only [hij, ite_false] at h0 ⊢
      linarith
  · have hij : i ≠ j := red_ne h ho
    simp only [hij, ite_false] at h0 ⊢
    linarith

end LeapsInBounds.Proofs.BookRamsey410
