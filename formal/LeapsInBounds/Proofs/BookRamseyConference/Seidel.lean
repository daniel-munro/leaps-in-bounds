import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-!
# Seidel matrix and Seidel border of a conference graph

Let `A` be the adjacency matrix of a strongly regular graph with parameters `(4m+1, 2m, m-1, m)`,
written as `A² = m I - A + m J` with `A J = J A = 2m J`. The Seidel matrix `S = J - I - 2A` then
has zero row and column sums and `S² = (4m+1) I - J`. The Seidel border `C = [0 1ᵀ; 1 S]` has
`C² = (4m+1) I`.
-/

namespace LeapsInBounds.Proofs.BookRamseyConference

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The square of the Seidel matrix of a conference graph. -/
theorem seidel_sq (A J : Matrix ι ι ℤ) (m : ℤ)
    (hJJ : J * J = (4 * m + 1) • J) (hAJ : A * J = (2 * m) • J) (hJA : J * A = (2 * m) • J)
    (hAA : A * A = m • 1 - A + m • J) :
    (J - 1 - 2 • A) * (J - 1 - 2 • A) = (4 * m + 1) • (1 : Matrix ι ι ℤ) - J := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJJ, hJA, hAJ,
    hAA]
  module

/-- The Seidel matrix of a conference graph has zero row sums. -/
theorem seidel_row (A J : Matrix ι ι ℤ) (m : ℤ)
    (hJ1 : J *ᵥ (fun _ => 1) = (4 * m + 1) • fun _ => 1)
    (hA1 : A *ᵥ (fun _ => 1) = (2 * m) • fun _ => 1) :
    (J - 1 - 2 • A) *ᵥ (fun _ => (1 : ℤ)) = 0 := by
  rw [sub_mulVec, sub_mulVec, smul_mulVec, hJ1, hA1, one_mulVec]
  module

/-- The Seidel matrix of a conference graph has zero column sums. -/
theorem seidel_col (A J : Matrix ι ι ℤ) (m : ℤ)
    (hJ1 : (fun _ => 1) ᵥ* J = (4 * m + 1) • fun _ => 1)
    (hA1 : (fun _ => 1) ᵥ* A = (2 * m) • fun _ => 1) :
    (fun _ => (1 : ℤ)) ᵥ* (J - 1 - 2 • A) = 0 := by
  rw [vecMul_sub, vecMul_sub, vecMul_smul, hJ1, hA1, vecMul_one]
  module

/-- The Seidel border `[[0, 1ᵀ], [1, S]]`. -/
def border (S : Matrix ι ι ℤ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℤ :=
  fromBlocks 0 (of fun _ _ => 1) (of fun _ _ => 1) S

omit [Fintype ι] [DecidableEq ι] in
theorem border_symm (S : Matrix ι ι ℤ) (h : Sᵀ = S) : (border S)ᵀ = border S := by
  rw [border, fromBlocks_transpose, h]
  rfl

/-- The square of the Seidel border. -/
theorem border_sq (S : Matrix ι ι ℤ) (N : ℤ) (hcard : (Fintype.card ι : ℤ) = N)
    (hrow : S *ᵥ (fun _ => 1) = 0) (hcol : (fun _ => 1) ᵥ* S = 0)
    (hSS : S * S = N • 1 - of fun _ _ => 1) :
    border S * border S = N • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℤ) := by
  rw [border, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    simp [Matrix.mul_apply, hcard]
  · refine Matrix.ext fun i j => ?_
    have h := congrFun hcol j
    simp only [vecMul, dotProduct, one_mul, Pi.zero_apply] at h
    simpa [Matrix.mul_apply] using h
  · refine Matrix.ext fun i j => ?_
    have h := congrFun hrow i
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at h
    simpa [Matrix.mul_apply] using h
  · rw [hSS]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, mul_one, Fintype.sum_unique, smul_eq_mul]
    ring

end LeapsInBounds.Proofs.BookRamseyConference
