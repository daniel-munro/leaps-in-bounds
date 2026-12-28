module

public import LeapsInBounds.Proofs.HeilbronnTriangleAffine

/-!
# A rational upper bound for the swept angle

For the weighted ear inequality of `HeilbronnTriangleAffine`, put `a = θ/(4+θ)`
and `x = 2t-1`. The integrand becomes `((1-a)/(1-a x^2))^2`. For `u = 1-a x^2`
we bound its primitive with respect to `x` by differentiating

    (1-a)^2 x P(u) / (u Q(u)).

The polynomials are from a diagonal Padé approximant at `u = 1`. Only a
polynomial identity is needed for the proof. The derivative overshoots by
a nonnegative multiple of `(1-u)^13`. All coefficients in `Q` are positive.
This gives a single rational test throughout the range of weights.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.HeilbronnRationalAngle

open LeapsInBounds.Proofs.HeilbronnTriangleAffine

noncomputable def P (u : ℝ) : ℝ :=
  23316480 + 440704832 * u + 2090288704 * u^2 + 3406809696 * u^3 +
  2006899528 * u^4 + 382234745 * u^5 + 15728640 * u^6

noncomputable def Q (u : ℝ) : ℝ :=
  46126080 + 761080320 * u + 2854051200 * u^2 + 3329726400 * u^3 +
  1248647400 * u^4 + 124864740 * u^5 + 1486485 * u^6

private noncomputable def dP (u : ℝ) : ℝ :=
  440704832 + 2 * 2090288704 * u + 3 * 3406809696 * u^2 +
  4 * 2006899528 * u^3 + 5 * 382234745 * u^4 + 6 * 15728640 * u^5

private noncomputable def dQ (u : ℝ) : ℝ :=
  761080320 + 2 * 2854051200 * u + 3 * 3329726400 * u^2 +
  4 * 1248647400 * u^3 + 5 * 124864740 * u^4 + 6 * 1486485 * u^5

private theorem P_deriv (u : ℝ) : HasDerivAt P (dP u) u := by
  have h : HasDerivAt (fun y : ℝ => y) 1 u := hasDerivAt_id u
  have h1 := (h.const_mul 440704832).const_add 23316480
  have h2 := h1.add ((hasDerivAt_pow 2 u).const_mul 2090288704)
  have h3 := h2.add ((hasDerivAt_pow 3 u).const_mul 3406809696)
  have h4 := h3.add ((hasDerivAt_pow 4 u).const_mul 2006899528)
  have h5 := h4.add ((hasDerivAt_pow 5 u).const_mul 382234745)
  have h6 := h5.add ((hasDerivAt_pow 6 u).const_mul 15728640)
  refine h6.congr_deriv ?_
  unfold dP
  norm_num
  ring

private theorem Q_deriv (u : ℝ) : HasDerivAt Q (dQ u) u := by
  have h : HasDerivAt (fun y : ℝ => y) 1 u := hasDerivAt_id u
  have h1 := (h.const_mul 761080320).const_add 46126080
  have h2 := h1.add ((hasDerivAt_pow 2 u).const_mul 2854051200)
  have h3 := h2.add ((hasDerivAt_pow 3 u).const_mul 3329726400)
  have h4 := h3.add ((hasDerivAt_pow 4 u).const_mul 1248647400)
  have h5 := h4.add ((hasDerivAt_pow 5 u).const_mul 124864740)
  have h6 := h5.add ((hasDerivAt_pow 6 u).const_mul 1486485)
  refine h6.congr_deriv ?_
  unfold dQ
  norm_num
  ring

set_option maxHeartbeats 1000000 in
private theorem residual (u : ℝ) :
    (2-u) * P u * Q u - 2*(1-u)*u * (dP u * Q u - P u * dQ u) =
      Q u ^ 2 + 23380387430400 * (1-u)^13 := by
  unfold P Q dP dQ
  ring

private theorem q_pos {u : ℝ} (h : 0 < u) : 0 < Q u := by
  unfold Q
  positivity

private noncomputable def f (a x : ℝ) : ℝ :=
  x * P (1-a*x^2) / ((1-a*x^2) * Q (1-a*x^2))

set_option maxHeartbeats 1000000 in
private theorem f_deriv {a x : ℝ} (hu : 0 < 1-a*x^2) :
    HasDerivAt (f a)
      (((1-a*x^2)^2)⁻¹ + 23380387430400 * (a*x^2)^13 /
        ((1-a*x^2) * Q (1-a*x^2))^2) x := by
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hv : HasDerivAt (fun y : ℝ => 1-a*y^2) (-2*a*x) x := by
    refine (((hasDerivAt_pow 2 x).const_mul a).const_sub 1).congr_deriv ?_
    norm_num
    ring
  have hp := (P_deriv (1-a*x^2)).comp x hv
  have hq := (Q_deriv (1-a*x^2)).comp x hv
  have hne := (mul_pos hu (q_pos hu)).ne'
  refine ((hid.mul hp).div (hv.mul hq) hne).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  have hr := residual (1-a*x^2)
  rw [show 1-(1-a*x^2) = a*x^2 by ring] at hr
  have hn := hu.ne'
  have hqn := (q_pos hu).ne'
  field_simp
  linear_combination hr

set_option maxHeartbeats 1000000 in
/-- An upper bound valid for any nonnegative slope weight. -/
theorem swept {θ : ℝ} (hθ : 0 ≤ θ) :
    VV θ 1 ≤ (4/(4+θ)) * P (4/(4+θ)) / Q (4/(4+θ)) := by
  set a := θ/(4+θ) with ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hc : 1-a = 4/(4+θ) := by rw [ha]; field_simp; ring
  have hc0 : 0 < 1-a := by rw [hc]; positivity
  let F := fun t : ℝ => ((1-a)^2/2) * f a (2*t-1) - VV θ t
  let g := fun t : ℝ => (1-a)^2 * (23380387430400 * (a*(2*t-1)^2)^13 /
      ((1-a*(2*t-1)^2) * Q (1-a*(2*t-1)^2))^2)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (g t) t := by
    intro t ht
    have h0 := ht.1
    have h1 := ht.2
    have hu : 1-a*(2*t-1)^2 = (1-a)*(1+θ*(t*(1-t))) := by
      rw [ha]
      field_simp
      ring
    have ht0 : 0 ≤ t * (1-t) := mul_nonneg h0 (sub_nonneg.mpr h1)
    have ht1 : 0 < 1 + θ * (t*(1-t)) := by positivity
    have hpos : 0 < 1-a*(2*t-1)^2 := by rw [hu]; exact mul_pos hc0 ht1
    have hd : HasDerivAt (fun s : ℝ => 2*s-1) 2 t := by
      have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      refine ((hid.const_mul 2).sub_const 1).congr_deriv ?_
      ring
    have hf := (f_deriv hpos).comp t hd
    refine ((hf.const_mul ((1-a)^2/2)).sub (hasDerivAt_VV θ t)).congr_deriv ?_
    have hv : (1-a)^2 * ((1-a*(2*t-1)^2)^2)⁻¹ = vv θ t := by
      rw [hu]
      unfold vv
      rw [max_eq_left hθ, max_eq_left ht0]
      have := hc0.ne'
      have := ht1.ne'
      field_simp
    dsimp only [g]
    linear_combination hv
  have hmono : MonotoneOn F (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc 0 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t _
    dsimp only [g]
    positivity
  have h := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hf : f a 1 = P (1-a) / ((1-a)*Q (1-a)) := by simp [f]
  have hf' : f a (-1) = -f a 1 := by simp [f, neg_div]
  dsimp only [F] at h
  rw [show (2:ℝ)*0-1 = -1 by ring, show (2:ℝ)*1-1 = 1 by ring, hf', hf, VV_zero] at h
  have he : (1-a)^2 * (P (1-a) / ((1-a)*Q (1-a))) =
      (1-a)*P (1-a)/Q (1-a) := by
    have := hc0.ne'
    have := (q_pos hc0).ne'
    field_simp
  rw [← hc, ← he]
  linarith

end LeapsInBounds.Proofs.HeilbronnRationalAngle
