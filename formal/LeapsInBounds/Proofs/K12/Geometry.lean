module

public import LeapsInBounds.Statements.KissingNumber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace LeapsInBounds.KissingNumber

/-- Integer directions may have different lengths. A common positive lower bound on
their lengths and an upper bound on distinct inner products suffice after normalization. -/
theorem of_integer_separation {n k : ℕ} (a : Fin k → Fin n → ℤ) (R : ℕ)
    (hR : 0 < R)
    (hn : ∀ i, (R : ℤ)^2 ≤ ∑ t, a i t * a i t)
    (hd : ∀ i j, i ≠ j → 2 * (∑ t, a i t * a j t) ≤ (R : ℤ)^2) :
    LowerBound n k := by
  let u (i : Fin k) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun t => (a i t : ℝ))
  have dot (i j : Fin k) :
      inner ℝ (u i) (u j) = ((∑ t, a i t * a j t : ℤ) : ℝ) := by
    simp [u, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have lower (i : Fin k) : (R : ℝ) ≤ ‖u i‖ := by
    have h : (R : ℝ)^2 ≤ ((∑ t, a i t * a i t : ℤ) : ℝ) := by
      exact_mod_cast hn i
    rw [← dot, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (u i)]
  have pos (i : Fin k) := lt_of_lt_of_le hR' (lower i)
  let x (i : Fin k) : EuclideanSpace ℝ (Fin n) := ‖u i‖⁻¹ • u i
  have unit (i : Fin k) : ‖x i‖ = 1 := by
    simp [x, norm_smul, (pos i).ne']
  refine ⟨x,unit,?_⟩
  intro i j hij
  have h : 2 * inner ℝ (u i) (u j) ≤ (R : ℝ)^2 := by
    rw [dot]
    exact_mod_cast hd i j hij
  have product := mul_le_mul (lower i) (lower j) hR'.le (norm_nonneg (u i))
  have hb : 2 * inner ℝ (u i) (u j) ≤ ‖u i‖ * ‖u j‖ := by nlinarith
  have pair : 2 * inner ℝ (x i) (x j) ≤ 1 := by
    dsimp [x]
    rw [real_inner_smul_left, real_inner_smul_right]
    calc
      _ = (2 * inner ℝ (u i) (u j)) / (‖u i‖ * ‖u j‖) := by
        rw [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ 1 := (div_le_one (mul_pos (pos i) (pos j))).mpr hb
  rw [dist_eq_norm]
  have ds := norm_sub_sq_real (x i) (x j)
  rw [unit,unit] at ds
  nlinarith [norm_nonneg (x i - x j)]

end LeapsInBounds.KissingNumber
