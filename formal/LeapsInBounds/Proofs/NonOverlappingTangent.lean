module

public import LeapsInBounds.Statements.NonOverlappingCode
import all LeapsInBounds.Proofs.NonOverlappingBlackburn
import LeapsInBounds.Proofs.NonOverlappingDecomposition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A rational tangent for the finite binary bound

To maximize (2x-1)/((2+x)x^n), bound the numerator divided by 2+x
by its tangent at t, and bound x^n from below by its tangent at r.
The rational choice below makes these two lines proportional.
-/

noncomputable section
namespace LeapsInBounds.Proofs.WordTails
open Finset LeapsInBounds.NonOverlappingCode
open LeapsInBounds.Proofs.NonOverlappingDecomposition
open LeapsInBounds.Proofs.NonOverlappingBlackburn

set_option maxHeartbeats 1500000

theorem tangent_power {n : ℕ} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    ((n : ℝ)*ρ - ((n : ℝ)-1)*r) * r^n ≤ r * ρ^n := by
  let δ : ℝ := 1 - ρ/r
  have hd : δ < 1 := by
    dsimp [δ]
    linarith [div_pos hρ hr]
  have hbern : 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
    have h1δ : 0 ≤ 1 - δ := by linarith
    have hgen : ∀ k : ℕ, 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        have hmul := mul_le_mul_of_nonneg_right ih h1δ
        rw [pow_succ]
        nlinarith [sq_nonneg δ]
    exact hgen n
  have h1sub : 1 - δ = ρ / r := by dsimp [δ]; ring
  rw [h1sub, div_pow] at hbern
  have hle := (le_div_iff₀ (pow_pos hr n)).mp hbern
  have heq : (n : ℝ)*ρ - ((n : ℝ)-1)*r = r * (1 - (n : ℝ) * δ) := by
    dsimp [δ]
    field_simp
    ring
  rw [heq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle hr.le

def point (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ)*(2+2*t-2*t^2)/(5*((n : ℝ)-1))

theorem tangent_bound {n : ℕ} {ρ m t : ℝ} (hn : 30 ≤ n) (hρ : 0 < ρ)
    (h : (2+ρ)*(m * ρ^n) ≤ 2*(2*ρ-1)) (hr : 0 < point n t) :
    (n : ℝ) * (2+t)^2 * (point n t)^n * m ≤ 10 * point n t := by
  set r := point n t
  have hnR : (30 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n:ℝ)-1 := by linarith
  have eq : 5 * ((n:ℝ)-1) * r = (n:ℝ)*(2+2*t-2*t^2) := by
    dsimp [r, point]
    field_simp
  have slope : (2+t)^2 * (m * ρ^n) ≤ 10*ρ-4-4*t+4*t^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2+ρ by linarith)
    have hlin := mul_le_mul_of_nonneg_left h (sq_nonneg (2+t))
    linarith only [hlin, sq_nonneg (ρ-t)]
  have heq : (n:ℝ) * (10*ρ-4-4*t+4*t^2) = 10*((n:ℝ)*ρ-((n:ℝ)-1)*r) := by
    linarith only [eq]
  apply le_of_mul_le_mul_right _ (pow_pos hρ n)
  calc
    _ = ((n:ℝ) * ((2+t)^2 * (m * ρ^n))) * r^n := by ring
    _ ≤ ((n:ℝ) * (10*ρ-4-4*t+4*t^2)) * r^n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg n)) (pow_nonneg hr.le _)
    _ = 10 * (((n:ℝ)*ρ-((n:ℝ)-1)*r)*r^n) := by rw [heq, mul_assoc]
    _ ≤ 10 * (r*ρ^n) :=
      mul_le_mul_of_nonneg_left (tangent_power hρ hr) (by norm_num)
    _ = _ := by ring

end LeapsInBounds.Proofs.WordTails
