module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A quantitative product bound from three moments

Along the segment from the identity, differentiate the log of the product.
A rational majorant for that derivative is sharp on the two target
eigenvalues. A polynomial comparison up to time one and a quadratic
comparison just beyond it avoid numerical estimates of logarithms.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.EvenDet
open Finset Real
set_option maxHeartbeats 2400000
noncomputable section

variable {n : ℕ}
def gap (y : Fin n → ℝ) (t : ℝ) :=
  (∑ i, Real.log (1+t*y i)) - 2*Real.log (1+t)
def speed (y : Fin n → ℝ) (t : ℝ) :=
  (∑ i, y i/(1+t*y i)) - 2/(1+t)

theorem gap_diff (y : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hy : ∀ i, 0 < 1+t*y i) : HasDerivAt (gap y) (speed y t) t := by
  have single (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
      HasDerivAt (fun z => Real.log (1+z*y i)) (y i/(1+t*y i)) t := by
    have h := (((hasDerivAt_id' t).mul_const (y i)).const_add 1).log (hy i).ne'
    simpa using h
  have rhs : HasDerivAt (fun z => 2*Real.log (1+z)) (2/(1+t)) t := by
    have h := (((hasDerivAt_id' t).const_add 1).log (by linarith : (1:ℝ)+t ≠ 0)).const_mul 2
    simpa [div_eq_mul_inv] using h
  exact (HasDerivAt.fun_sum single).sub rhs

theorem speed_bound (y : Fin n → ℝ) {t E T : ℝ} (ht : 0 ≤ t)
    (hy : ∀ i, 0 < 1+t*y i)
    (h₁ : ∑ i, y i = 2) (h₂ : ∑ i, y i ^ 2 = 2+E)
    (h₃ : ∑ i, y i ^ 3 ≤ 2+3*E-T) :
    (1+t)^2 * speed y t ≤ -E*t*(1-t) - T*t^2 := by
  have aux (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
      (1+t)^2 * (y i/(1+t*y i)) ≤
      (1+t)^2 * y i - (t*(1+2*t)) * y i ^ 2 + t^2 * y i ^ 3 := by
    rw [← mul_div_assoc,div_le_iff₀ (hy i)]
    linarith only [mul_nonneg (pow_nonneg ht 3) (sq_nonneg (y i*(1-y i)))]
  have b := sum_le_sum aux
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,h₁,h₂] at b
  have ht' : 0 < 1+t := by linarith
  have a : (1+t)^2*(2/(1+t)) = 2*(1+t) := by field_simp
  rw [speed,mul_sub,a]
  linarith only [b,mul_le_mul_of_nonneg_left h₃ (sq_nonneg t)]

def saved (E T t : ℝ) := E*((10*t^2-12*t^3+4*t^4)/27) + T*t^3/12
def saving (E T t : ℝ) := E*(t*(1-t)*(20-16*t)/27) + T*t^2/4

theorem saving_diff (E T t : ℝ) : HasDerivAt (saved E T) (saving E T t) t := by
  have h := hasDerivAt_id' t
  have a := ((((((h.pow 2).const_mul 10).sub ((h.pow 3).const_mul 12)).add
    ((h.pow 4).const_mul 4)).div_const 27).const_mul E).add
    (((h.pow 3).const_mul T).div_const 12)
  unfold saved saving
  convert a using 1
  ring

theorem early {t E T v : ℝ} (he : 0 ≤ E) (hl : 0 ≤ T) (ha : 0 ≤ t) (hb : t ≤ 1)
    (hbnd : (1+t)^2 * v ≤ -E*t*(1-t) - T*t^2) : v + saving E T t ≤ 0 := by
  have a := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he ha) (sub_nonneg.mpr hb))
    (sq_nonneg (2*t-1))) (by linarith : 0 ≤ 4*t+7)
  have b := mul_nonneg (mul_nonneg hl (sq_nonneg t)) (by nlinarith : 0 ≤ 4-(1+t)^2)
  apply le_of_mul_le_mul_left _ (show 0 < (1+t)^2 by positivity)
  unfold saving
  linarith only [a,b,hbnd]

theorem late {t E T v : ℝ} (he : 0 ≤ E) (hl : 0 ≤ T) (ha : 1 ≤ t)
    (hbnd : (1+t)^2 * v ≤ -E*t*(1-t) - T*t^2) : v - E*(t-1)/4 ≤ 0 := by
  have a := mul_nonneg (mul_nonneg he (sub_nonneg.mpr ha)) (sq_nonneg (t-1))
  have b := mul_nonneg hl (sq_nonneg t)
  have c : 0 < 1+t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (1+t)^2 by positivity)
  linarith only [a,b,hbnd]

theorem falling {a b : ℝ} {g v : ℝ → ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (v t) t)
    (hv : ∀ t ∈ Set.Icc a b, v t ≤ 0) : g b ≤ g a := by
  have anti : AntitoneOn g (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t h => (hg t h).continuousAt.continuousWithinAt
    · exact fun t h => (hg t (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro t h
      rw [(hg t (interior_subset h)).deriv]
      exact hv t (interior_subset h)
  exact anti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

theorem gain (y : Fin n → ℝ) {E T b : ℝ} (he : 0 ≤ E) (hl : 0 ≤ T)
    (ha : 1 ≤ b) (hb : b ≤ 17/16) (hy : ∀ i, 0 < 1+b*y i)
    (h₁ : ∑ i, y i = 2) (h₂ : ∑ i, y i ^ 2 = 2+E)
    (h₃ : ∑ i, y i ^ 3 ≤ 2+3*E-T) :
    gap y b ≤ -(E+T)/14 := by
  have pos (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ b) (i : Fin n) : 0 < 1+t*y i := by
    rcases le_total 0 (y i) with e|e
    · linarith only [mul_nonneg ht e]
    · linarith only [hy i,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) e]
  have first : gap y 1 + saved E T 1 ≤ gap y 0 + saved E T 0 := by
    apply falling (g:=fun t => gap y t + saved E T t) (v:=fun t => speed y t + saving E T t)
      (by norm_num : (0:ℝ) ≤ 1)
    · intro t ht
      exact (gap_diff y ht.1 (pos t ht.1 (ht.2.trans ha))).add (saving_diff E T t)
    · intro t ht
      exact early he hl ht.1 ht.2
        (speed_bound y ht.1 (pos t ht.1 (ht.2.trans ha)) h₁ h₂ h₃)
  have second : gap y b - E*(b-1)^2/8 ≤ gap y 1 - E*(1-1)^2/8 := by
    apply falling (g:=fun t => gap y t - E*(t-1)^2/8) (v:=fun t => speed y t - E*(t-1)/4) ha
    · intro t ht
      have a : 0 ≤ t := by linarith [ht.1]
      have d : HasDerivAt (fun z : ℝ => E*(z-1)^2/8) (E*(t-1)/4) t := by
        convert (((((hasDerivAt_id' t).sub_const 1).pow 2).const_mul E).div_const 8) using 1
        ring
      exact (gap_diff y a (pos t a ht.2)).sub d
    · intro t ht
      have a : 0 ≤ t := by linarith [ht.1]
      exact late he hl ht.1 (speed_bound y a (pos t a ht.2) h₁ h₂ h₃)
  have e : gap y 0 = 0 := by simp [gap]
  have d : (b-1)^2 ≤ 1/256 := by nlinarith
  unfold saved at first
  linarith only [he,hl,e,first,second,mul_le_mul_of_nonneg_left d he]

end
end LeapsInBounds.Proofs.EvenDet
