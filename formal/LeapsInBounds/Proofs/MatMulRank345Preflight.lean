import LeapsInBounds.Statements.MatMulRank
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
# From the Challenge for `⟨3, 4, 5⟩` to `LowerBound 3 4 5 39`

The certificate `matmul-rank-3-4-5-lower-39` attests a proof of
`MatMulRank.rank_three_four_five_ge_39 : 39 ≤ tensorRank K 3 4 5` for every field `K`, with the
Challenge at
https://github.com/pjrpjr/mm345-rank-ge-39/blob/45519d7ab1f9d993bb331efa06367ccdd97fb68e/MM345Cert/Challenge.lean.
The Challenge states it with its own definitions, copied here (in a different namespace), and
this module proves that the Challenge's theorem, specialized to `ℂ`, implies the statement here:
a decomposition of `⟨3, 4, 5⟩` into `r` terms gives a bilinear algorithm of length `r`.
-/

namespace LeapsInBounds.Proofs.MatMulRank345Preflight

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

/-- A decomposition of `⟨n, m, p⟩` into `r` terms gives a bilinear algorithm of length `r`. -/
private noncomputable def algorithm {n m p r : ℕ} (u : Fin r → Fin n → Fin m → ℂ)
    (v : Fin r → Fin m → Fin p → ℂ) (w : Fin r → Fin p → Fin n → ℂ)
    (hd : IsDecomposition u v w) : BilinearAlgorithm ℂ n m p r where
  alpha t := form (u t)
  beta t := form (v t)
  coeff t := fun i k => w t k i
  correct A B := by
    ext i₀ k₀
    simp only [Matrix.sum_apply, form, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_apply]
    calc ∑ j, A i₀ j * B j k₀
        = ∑ i, ∑ j, ∑ j', ∑ k, A i j * B j' k *
            (if j = j' ∧ k = k₀ ∧ i₀ = i then 1 else 0) := by
          simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
      _ = ∑ i, ∑ j, ∑ j', ∑ k, ∑ t, A i j * B j' k * (u t i j * v t j' k * w t k₀ i₀) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← hd i j j' k k₀ i₀, Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ t, ∑ j', ∑ k, A i j * B j' k * (u t i j * v t j' k * w t k₀ i₀) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun j' _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
      _ = ∑ t, ∑ i, ∑ j, ∑ j', ∑ k, A i j * B j' k * (u t i j * v t j' k * w t k₀ i₀) := by
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
      _ = ∑ t, (∑ i, ∑ j, u t i j * A i j) * (∑ j', ∑ k, v t j' k * B j' k) * w t k₀ i₀ := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring

/-- The Challenge's theorem `MatMulRank.rank_three_four_five_ge_39`, specialized to `ℂ`, implies
`LowerBound 3 4 5 39`. -/
theorem lowerBound_of_challenge (h : ∀ (K : Type) [Field K], 39 ≤ tensorRank K 3 4 5) :
    LowerBound 3 4 5 39 := by
  rintro r ⟨u, v, w, hd⟩
  exact (h ℂ).trans (Nat.sInf_le ⟨algorithm u v w hd⟩)

end LeapsInBounds.Proofs.MatMulRank345Preflight
