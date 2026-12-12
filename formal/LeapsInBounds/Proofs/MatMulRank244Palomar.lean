import LeapsInBounds.Statements.MatMulRank
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
# From the Palomar Challenge for `⟨4, 2, 4⟩` to `LowerBound 2 4 4 26`

The certificate `matmul-rank-2-4-4-lower-26` is attested by Palomar, which checked a proof of
`MatMulRank.rank_four_two_four_eq_26 : tensorRank K 4 2 4 = 26` for every field `K`
(PALOMAR-2026-11-26-000064 v1, Challenge at
https://github.com/Justus42/matmul-rank-n2m/blob/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean/MatMulRank/Challenge.lean).
The Challenge states it with its own definitions, copied here (in a different
namespace), and this module proves that the Challenge's theorem, specialized to `ℂ`,
implies the statement here: a decomposition of `⟨2, 4, 4⟩` into `r` terms gives, by a
cyclic permutation of the tensor factors, a bilinear algorithm of length `r` for
`⟨4, 2, 4⟩`.
-/

namespace LeapsInBounds.Proofs.MatMulRank244Palomar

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

/-- The linear form `A ↦ ∑ k, ∑ i, c k i * A k i`. -/
private noncomputable def form {a b : ℕ} (c : Fin a → Fin b → ℂ) : Matrix (Fin a) (Fin b) ℂ →ₗ[ℂ] ℂ where
  toFun A := ∑ k, ∑ i, c k i * A k i
  map_add' A B := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' x A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A decomposition of `⟨2, 4, 4⟩` into `r` terms gives a bilinear algorithm of length `r` for
`⟨4, 2, 4⟩`. -/
private noncomputable def algorithm {r : ℕ} (u : Fin r → Fin 2 → Fin 4 → ℂ) (v : Fin r → Fin 4 → Fin 4 → ℂ)
    (w : Fin r → Fin 4 → Fin 2 → ℂ) (hd : IsDecomposition u v w) :
    BilinearAlgorithm ℂ 4 2 4 r where
  alpha t := form (w t)
  beta t := form (u t)
  coeff t := fun k j => v t j k
  correct A B := by
    ext k₀ j₀
    simp only [Matrix.sum_apply, form, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_apply]
    have key : ∀ k i i' j, ∑ t, w t k i * u t i' j * v t j₀ k₀ =
        if j = j₀ ∧ k₀ = k ∧ i = i' then 1 else 0 := by
      intro k i i' j
      rw [← hd i' j j₀ k₀ k i]
      exact Finset.sum_congr rfl fun _ _ => by ring
    calc ∑ i, A k₀ i * B i j₀
        = ∑ k, ∑ i, ∑ i', ∑ j, A k i * B i' j *
            (if j = j₀ ∧ k₀ = k ∧ i = i' then 1 else 0) := by
          simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
      _ = ∑ k, ∑ i, ∑ i', ∑ j, ∑ t, A k i * B i' j * (w t k i * u t i' j * v t j₀ k₀) := by
          simp only [← key, Finset.mul_sum]
      _ = ∑ t, ∑ k, ∑ i, ∑ i', ∑ j, A k i * B i' j * (w t k i * u t i' j * v t j₀ k₀) := by
          symm
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i' _
          rw [Finset.sum_comm]
      _ = ∑ t, (∑ k, ∑ i, w t k i * A k i) * (∑ i', ∑ j, u t i' j * B i' j) * v t j₀ k₀ := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i' _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring

/-- The Challenge's theorem `MatMulRank.rank_four_two_four_eq_26`, specialized to `ℂ`, implies
`LowerBound 2 4 4 26`. -/
theorem lowerBound_of_challenge (h : ∀ (K : Type) [Field K], tensorRank K 4 2 4 = 26) :
    LowerBound 2 4 4 26 := by
  rintro r ⟨u, v, w, hd⟩
  rw [← h ℂ]
  exact Nat.sInf_le ⟨algorithm u v w hd⟩

end LeapsInBounds.Proofs.MatMulRank244Palomar
