module

public import LeapsInBounds.Statements.KissingNumber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Kissing11Field

/-- Each pair (u,v) encodes the real coordinate (u + v√2)/6. -/
abbrev Row := Fin 11 → ℤ × ℤ

def gramA (r s : Row) : ℤ :=
  ∑ t, ((r t).1 * (s t).1 + 2 * (r t).2 * (s t).2)

def gramB (r s : Row) : ℤ :=
  ∑ t, ((r t).1 * (s t).2 + (r t).2 * (s t).1)

/-- Integer comparison with 18 in the real embedding of ℤ[√2]. -/
def le18 (a b : ℤ) : Bool :=
  if 0 ≤ b then decide (a ≤ 18 ∧ 2*b^2 ≤ (18-a)^2)
  else decide (a ≤ 18 ∨ (a-18)^2 ≤ 2*b^2)

def valid (r : Row) : Bool := decide (gramA r r = 36 ∧ gramB r r = 0)
def fits (r s : Row) : Bool := le18 (gramA r s) (gramB r s)

theorem le18_iff (a b : ℤ) :
    le18 a b = true ↔ (a : ℝ) + (b : ℝ) * Real.sqrt 2 ≤ 18 := by
  let x : ℝ := (b : ℝ) * Real.sqrt 2
  have xsq : x^2 = (2 : ℝ)*b^2 := by
    dsimp [x]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  change le18 a b = true ↔ (a : ℝ) + x ≤ 18
  by_cases hb : 0 ≤ b
  · have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have hx : 0 ≤ x := mul_nonneg hb' (Real.sqrt_nonneg _)
    simp only [le18, ite_eq_left hb, decide_eq_true_eq]
    constructor
    · rintro ⟨ha, hsq⟩
      have ha' : (a : ℝ) ≤ 18 := by exact_mod_cast ha
      have hs : x^2 ≤ (18-(a:ℝ))^2 := by rw [xsq]; exact_mod_cast hsq
      have hl := (sq_le_sq₀ hx (by linarith : 0 ≤ 18-(a:ℝ))).mp hs
      linarith
    · intro h
      have ha : (a:ℝ) ≤ 18 := by linarith
      have hs := (sq_le_sq₀ hx (by linarith : 0 ≤ 18-(a:ℝ))).mpr (by linarith : x ≤ 18-(a:ℝ))
      rw [xsq] at hs
      exact ⟨by exact_mod_cast ha, by exact_mod_cast hs⟩
  · have hb' : (b:ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hb))
    have hx : x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb' (Real.sqrt_nonneg _)
    simp only [le18, ite_eq_right hb, decide_eq_true_eq]
    by_cases ha : a ≤ 18
    · have ha' : (a:ℝ) ≤ 18 := by exact_mod_cast ha
      exact ⟨fun _ => by linarith, fun _ => Or.inl ha⟩
    · have ha' : (18:ℝ) < a := by exact_mod_cast (lt_of_not_ge ha)
      rw [or_iff_right ha]
      constructor
      · intro h
        have hs : ((a:ℝ)-18)^2 ≤ (-x)^2 := by
          rw [neg_sq, xsq]; exact_mod_cast h
        have hl := (sq_le_sq₀ (by linarith : 0 ≤ (a:ℝ)-18) (by linarith : 0 ≤ -x)).mp hs
        linarith
      · intro h
        have hs := (sq_le_sq₀ (by linarith : 0 ≤ (a:ℝ)-18) (by linarith : 0 ≤ -x)).mpr
          (by linarith : (a:ℝ)-18 ≤ -x)
        rw [neg_sq, xsq] at hs
        exact_mod_cast hs

/-- Numerator of an encoded coordinate; the Euclidean point has coordinate eval/6. -/
noncomputable def eval (r : Row) (t : Fin 11) : ℝ :=
  (r t).1 + (r t).2 * Real.sqrt 2

theorem gram_eval (r s : Row) :
    (∑ t, eval r t * eval s t) = (gramA r s : ℝ) + (gramB r s : ℝ) * Real.sqrt 2 := by
  simp only [eval, gramA, gramB, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination (↑(r t).2 * ↑(s t).2) * hs

theorem fits_iff (r s : Row) :
    fits r s = true ↔ (∑ t, eval r t * eval s t) ≤ 18 := by
  rw [gram_eval]
  exact le18_iff _ _

private noncomputable def center (r : Row) : EuclideanSpace ℝ (Fin 11) :=
  WithLp.toLp 2 fun t => eval r t / 6

private theorem gram_real (r s : Row) :
    36 * inner ℝ (center r) (center s) = (gramA r s : ℝ) + (gramB r s : ℝ) * Real.sqrt 2 := by
  rw [← gram_eval]
  simp only [center, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring
/-- An 11-dimensional kissing configuration over ℤ[√2]/6, checked by integer Gram tests. -/
theorem of_rows {k : ℕ} (rows : Fin k → Row) (hn : ∀ i, valid (rows i) = true)
    (hd : ∀ i j, i ≠ j → fits (rows i) (rows j) = true) :
    LeapsInBounds.KissingNumber.LowerBound 11 k := by
  have unit (i : Fin k) : ‖center (rows i)‖ = 1 := by
    have ok : gramA (rows i) (rows i) = 36 ∧ gramB (rows i) (rows i) = 0 :=
      of_decide_eq_true (hn i)
    have h := gram_real (rows i) (rows i)
    rw [ok.1, ok.2, real_inner_self_eq_norm_sq] at h
    norm_num at h
    rcases h with h | h
    · exact h
    · linarith [norm_nonneg (center (rows i))]
  refine ⟨fun i => center (rows i),unit,?_⟩
  intro i j hij
  have h := (le18_iff _ _).mp (hd i j hij)
  rw [← gram_real] at h
  have ds := norm_sub_sq_real (center (rows i)) (center (rows j))
  rw [unit,unit] at ds
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (center (rows i) - center (rows j))]

end Kissing11Field



