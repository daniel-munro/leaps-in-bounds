import LeapsInBounds.Statements.MatMulRank
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
# From Jeserigk's general bounds to `LowerBound`

Palomar checked proofs of three lower bounds on ranks of matrix multiplication over every field
(PALOMAR-2026-12-19-000180 v1, Challenge at
https://github.com/Justus42/matmul-rank-n2m/blob/8b2ee0288343be4470f21c7d3177c7a513337194/lean/MatMulRank/ChallengePlusOne.lean):
`MatMulRank.yang_plus_one_all`, `MatMulRank.stapleton_plus_one_all` and
`MatMulRank.three_three_plus_one_ge_five`. The Challenge states them with its own definitions,
copied here (in a different namespace), and this module proves that they imply the statements
here: a decomposition of `⟨a, b, c⟩` into `r` terms gives, by a permutation of the tensor
factors, a bilinear algorithm of length `r` for `⟨b, a, c⟩`. The certificates for lower bounds
on `matmul-rank-{a}-{b}-{c}` attested by that entry use these theorems. Jeserigk's theorems
themselves aren't proved here.
-/

namespace LeapsInBounds.Proofs.MatMulRankJeserigk

open scoped BigOperators

universe u

-- Copied from the Challenge's shared definitions, with shorter docstrings.

/-- A bilinear algorithm of length `r` for `⟨n, l, m⟩` matrix multiplication over `K`. -/
structure BilinearAlgorithm (K : Type u) [Field K] (n l m r : ℕ) where
  alpha : Fin r → (Matrix (Fin n) (Fin l) K →ₗ[K] K)
  beta : Fin r → (Matrix (Fin l) (Fin m) K →ₗ[K] K)
  coeff : Fin r → Matrix (Fin n) (Fin m) K
  correct : ∀ (A : Matrix (Fin n) (Fin l) K) (B : Matrix (Fin l) (Fin m) K),
    A * B = ∑ k : Fin r, (alpha k A * beta k B) • coeff k

/-- `R_K(⟨n, l, m⟩)`, as in the Challenge. -/
noncomputable def tensorRank (K : Type u) [Field K] (n l m : ℕ) : ℕ :=
  sInf {r : ℕ | Nonempty (BilinearAlgorithm K n l m r)}

/-- The type of the Challenge's `MatMulRank.yang_plus_one_all`, for fields in `Type`. -/
def YangPlusOne : Prop :=
  ∀ (K : Type) [Field K] (n m : ℕ), 4 ≤ n → n ≤ m → (n + 2) * m + n - 2 ≤ tensorRank K n 2 m

/-- The type of the Challenge's `MatMulRank.stapleton_plus_one_all`, for fields in `Type`. -/
def StapletonPlusOne : Prop :=
  ∀ (K : Type) [Field K] (n p m : ℕ), 4 ≤ n → 3 ≤ p → n ≤ m →
    (n + p) * m + n - 1 ≤ tensorRank K n p m

/-- The type of the Challenge's `MatMulRank.three_three_plus_one_ge_five`, for fields in
`Type`. -/
def ThreeThreePlusOne : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ), 5 ≤ m → 6 * m + 2 ≤ tensorRank K 3 3 m

open LeapsInBounds.MatMulRank

/-- The linear form `A ↦ ∑ i, ∑ j, c i j * A i j`. -/
private noncomputable def form {a b : ℕ} (c : Fin a → Fin b → ℂ) :
    Matrix (Fin a) (Fin b) ℂ →ₗ[ℂ] ℂ where
  toFun A := ∑ i, ∑ j, c i j * A i j
  map_add' A B := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' x A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A decomposition of `⟨a, b, c⟩` into `r` terms gives a bilinear algorithm of length `r` for
`⟨b, a, c⟩`. -/
private noncomputable def algorithm {a b c r : ℕ} (u : Fin r → Fin a → Fin b → ℂ)
    (v : Fin r → Fin b → Fin c → ℂ) (w : Fin r → Fin c → Fin a → ℂ)
    (hd : IsDecomposition u v w) : BilinearAlgorithm ℂ b a c r where
  alpha t := form fun j i => u t i j
  beta t := form fun i k => w t k i
  coeff t := fun j k => v t j k
  correct A B := by
    ext j₀ k₀
    simp only [Matrix.sum_apply, form, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_apply]
    calc ∑ i, A j₀ i * B i k₀
        = ∑ j, ∑ i, ∑ i', ∑ k, A j i * B i' k *
            (if j = j₀ ∧ k₀ = k ∧ i' = i then 1 else 0) := by
          simp [ite_and]
      _ = ∑ j, ∑ i, ∑ i', ∑ k, ∑ t, A j i * B i' k * (u t i j * v t j₀ k₀ * w t k i') := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← hd i j j₀ k₀ k i', Finset.mul_sum]
      _ = ∑ t, ∑ j, ∑ i, ∑ i', ∑ k, A j i * B i' k * (u t i j * v t j₀ k₀ * w t k i') := by
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ t, (∑ j, ∑ i, u t i j * A j i) * (∑ i', ∑ k, w t k i' * B i' k) * v t j₀ k₀ := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring

/-- A lower bound on the Challenge's rank of `⟨b, a, c⟩` over `ℂ` is one on `⟨a, b, c⟩` here. -/
theorem lowerBound_of_le_tensorRank {a b c N : ℕ} (h : N ≤ tensorRank ℂ b a c) :
    LowerBound a b c N := by
  rintro r ⟨u, v, w, hd⟩
  exact h.trans (Nat.sInf_le ⟨algorithm u v w hd⟩)

/-- `R(⟨2, b, c⟩) ≥ (b + 2) c + b - 2` for `4 ≤ b ≤ c`. -/
theorem lowerBound_two (h : YangPlusOne) {b c : ℕ} (hb : 4 ≤ b) (hc : b ≤ c) :
    LowerBound 2 b c ((b + 2) * c + b - 2) :=
  lowerBound_of_le_tensorRank (h ℂ b c hb hc)

/-- `R(⟨a, b, c⟩) ≥ (b + a) c + b - 1` for `3 ≤ a` and `4 ≤ b ≤ c`. -/
theorem lowerBound_ge_three (h : StapletonPlusOne) {a b c : ℕ} (ha : 3 ≤ a) (hb : 4 ≤ b)
    (hc : b ≤ c) : LowerBound a b c ((b + a) * c + b - 1) :=
  lowerBound_of_le_tensorRank (h ℂ b a c hb ha hc)

/-- `R(⟨3, 3, c⟩) ≥ 6 c + 2` for `c ≥ 5`. -/
theorem lowerBound_three_three (h : ThreeThreePlusOne) {c : ℕ} (hc : 5 ≤ c) :
    LowerBound 3 3 c (6 * c + 2) :=
  lowerBound_of_le_tensorRank (h ℂ c hc)

example (h : YangPlusOne) : LowerBound 2 4 5 32 := lowerBound_two h (by decide) (by decide)
example (h : StapletonPlusOne) : LowerBound 6 6 6 77 :=
  lowerBound_ge_three h (by decide) (by decide) (by decide)
example (h : ThreeThreePlusOne) : LowerBound 3 3 5 32 := lowerBound_three_three h (by decide)

end LeapsInBounds.Proofs.MatMulRankJeserigk
