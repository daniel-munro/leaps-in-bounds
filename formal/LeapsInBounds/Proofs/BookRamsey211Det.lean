module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# A determinant obstruction of order 28

No integer matrix `M` of order 28 satisfies `M² = 65 I + 32 J`: then `det(M)² = det(65 I + 32 J) = 65^27 · 961`
(matrix determinant lemma), and `65^27 · 961` is not a perfect square. Used for `R(B_2, B_11) ≤ 28`.
-/

namespace LeapsInBounds.Proofs.BookRamsey211

open Matrix

/-- `65^27 · 961` is not a perfect square. -/
private theorem not_square (d : ℤ) (h : d ^ 2 = 65 ^ 27 * 961) : False := by
  have h1 : d.natAbs * d.natAbs = 65 ^ 27 * 961 := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_pow, sq, Int.natAbs_mul] using this
  have h2 : Nat.sqrt (65 ^ 27 * 961) * Nat.sqrt (65 ^ 27 * 961) ≠ 65 ^ 27 * 961 := by decide +kernel
  exact h2 ((Nat.exists_mul_self _).mp ⟨_, h1⟩)

/-- The determinant of `65 I + 32 J` of order 28. -/
private theorem det_65_32 :
    (65 • (1 : Matrix (Fin 28) (Fin 28) ℚ) + 32 • Matrix.of (fun _ _ => (1 : ℚ))).det = 65 ^ 27 * 961 := by
  have e : 65 • (1 : Matrix (Fin 28) (Fin 28) ℚ) + 32 • Matrix.of (fun _ _ => (1 : ℚ)) =
      (65 : ℚ) • (1 + replicateCol Unit (fun _ : Fin 28 => (32 / 65 : ℚ)) * replicateRow Unit (fun _ : Fin 28 => (1 : ℚ))) := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.mul_apply, Matrix.ofNat_apply] <;> norm_num
  rw [e, det_smul, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]
  norm_num

/-- No integer matrix of order 28 has square `65 I + 32 J`. -/
public theorem no_matrix (M : Matrix (Fin 28) (Fin 28) ℤ)
    (hM : M * M = 65 • 1 + 32 • Matrix.of (fun _ _ => (1 : ℤ))) : False := by
  have hdet : ((M.det : ℤ) : ℚ) ^ 2 = 65 ^ 27 * 961 := by
    have hmap : (Int.castRingHom ℚ).mapMatrix (M * M) =
        65 • (1 : Matrix (Fin 28) (Fin 28) ℚ) + 32 • Matrix.of (fun _ _ => (1 : ℚ)) := by
      rw [hM]; ext i j; by_cases h : i = j <;> simp [h, Matrix.ofNat_apply]; norm_num
    rw [← det_65_32, ← hmap, map_mul, det_mul, ← RingHom.map_det, pow_two]
    rfl
  apply not_square M.det
  exact_mod_cast hdet

end LeapsInBounds.Proofs.BookRamsey211
