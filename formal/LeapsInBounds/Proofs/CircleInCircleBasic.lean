module

public import LeapsInBounds.Statements.CircleInCircle

/-!
# Basic lower bounds for packing unit circles in a circle

The centers of a packing in a circle of radius `R` lie within `ρ = R - 1` of
its center, and are at distance at least 2 from each other. For `n` centers
`cᵢ`, `∑_{i<j} |cᵢ - cⱼ|² = n ∑ |cᵢ|² - |∑ cᵢ|² ≤ n² ρ²`, while the left side
is at least `4 · n(n - 1)/2`, so `ρ² ≥ 2(n - 1)/n`. This is optimal for
`n ≤ 3`:

- `R(1) ≥ 1`: a unit disk fits only in a circle of radius at least 1.
- `R(2) ≥ 2`: `ρ ≥ 1`.
- `R(3) ≥ 1 + 2√3/3`: `ρ² ≥ 4/3`.
-/

public section

namespace LeapsInBounds.Proofs.CircleInCircleBasic

open CircleInCircle

lemma add_mem_closedBall (p : Plane) {u v : ℝ} (h : u ^ 2 + v ^ 2 ≤ 1) :
    p + !₂[u, v] ∈ Metric.closedBall p 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
  simpa [Fin.sum_univ_two] using h

/-- Points at distance at most 1 from the center of a unit disk in the circle
of radius `R` are within `R` of the origin. -/
lemma shift_sq_le {R : ℝ} {p : Plane} (h : Metric.closedBall p 1 ⊆ Metric.closedBall (0 : Plane) R)
    {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≤ 1) : 0 ≤ R ∧ (p 0 + u) ^ 2 + (p 1 + v) ^ 2 ≤ R ^ 2 := by
  have hm := h (add_mem_closedBall p huv)
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hm
  simp only [Real.norm_eq_abs, sq_abs, PiLp.add_apply] at hm
  simp at hm
  have hS : 0 ≤ (p 0 + u) ^ 2 + (p 1 + v) ^ 2 := by positivity
  have hs := Real.sq_sqrt hS
  have hn := Real.sqrt_nonneg ((p 0 + u) ^ 2 + (p 1 + v) ^ 2)
  exact ⟨by linarith, by nlinarith⟩

/-- The center of a unit disk in the circle of radius `R` is within `R - 1` of
the origin. -/
lemma center_norm_sq {R : ℝ} {p : Plane} (h : Metric.closedBall p 1 ⊆ Metric.closedBall (0 : Plane) R) :
    1 ≤ R ∧ p 0 ^ 2 + p 1 ^ 2 ≤ (R - 1) ^ 2 := by
  set S := p 0 ^ 2 + p 1 ^ 2 with hS
  rcases (show 0 ≤ S by positivity).eq_or_lt with h0 | hpos
  · obtain ⟨hR, h1⟩ := shift_sq_le h (u := 1) (v := 0) (by norm_num)
    have a : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have b : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    rw [a, b] at h1
    refine ⟨by nlinarith, by rw [← h0]; positivity⟩
  · set n := √S with hn
    have n0 : 0 < n := Real.sqrt_pos.2 hpos
    have n2 : n ^ 2 = S := Real.sq_sqrt hpos.le
    have huv : (p 0 / n) ^ 2 + (p 1 / n) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, n2]; exact div_self hpos.ne'
    obtain ⟨hR, h1⟩ := shift_sq_le h huv.le
    have e : (p 0 + p 0 / n) ^ 2 + (p 1 + p 1 / n) ^ 2 = (n + 1) ^ 2 := by
      have : (p 0 + p 0 / n) ^ 2 + (p 1 + p 1 / n) ^ 2 = S * ((n + 1) / n) ^ 2 := by
        rw [hS]; field_simp
      rw [this, ← n2]; field_simp
    rw [e] at h1
    have : n + 1 ≤ R := by nlinarith
    exact ⟨by linarith, by rw [← n2]; nlinarith⟩

lemma four_le_dist_sq {n : ℕ} {R : ℝ} {c : Fin n → Plane} (h : IsPacking R c) {i j : Fin n}
    (hij : i ≠ j) : 4 ≤ (c i 0 - c j 0) ^ 2 + (c i 1 - c j 1) ^ 2 := by
  have h2 := (disjoint_ball_ball_iff one_pos one_pos).1 (h.2.2 i j hij)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at h2
  nlinarith [Real.sq_sqrt (show 0 ≤ (c i 0 - c j 0) ^ 2 + (c i 1 - c j 1) ^ 2 by positivity)]

/-- `R(1) ≥ 1`. -/
theorem lower_one : RadicalLowerBound 1 [(1, 1)] 1 := by
  intro R c hc
  have := (center_norm_sq (hc.2.1 0)).1
  simpa [radical] using this

/-- `R(2) ≥ 2`. -/
theorem lower_two : RadicalLowerBound 2 [(2, 1)] 1 := by
  intro R c hc
  obtain ⟨h1, a⟩ := center_norm_sq (hc.2.1 0)
  obtain ⟨-, b⟩ := center_norm_sq (hc.2.1 1)
  have d := four_le_dist_sq hc (i := 0) (j := 1) (by decide)
  simp only [radical]
  norm_num
  nlinarith [sq_nonneg (c 0 0 + c 1 0), sq_nonneg (c 0 1 + c 1 1)]

/-- `R(3) ≥ 1 + 2√3/3`. -/
theorem lower_three : RadicalLowerBound 3 [(3, 1), (2, 3)] 3 := by
  intro R c hc
  obtain ⟨h1, a⟩ := center_norm_sq (hc.2.1 0)
  obtain ⟨-, b⟩ := center_norm_sq (hc.2.1 1)
  obtain ⟨-, e⟩ := center_norm_sq (hc.2.1 2)
  have d01 := four_le_dist_sq hc (i := 0) (j := 1) (by decide)
  have d02 := four_le_dist_sq hc (i := 0) (j := 2) (by decide)
  have d12 := four_le_dist_sq hc (i := 1) (j := 2) (by decide)
  -- 12 ≤ ∑ |cᵢ - cⱼ|² = 3 ∑ |cᵢ|² - |∑ cᵢ|² ≤ 9 (R - 1)²
  have key : 4 ≤ 3 * (R - 1) ^ 2 := by
    nlinarith [sq_nonneg (c 0 0 + c 1 0 + c 2 0), sq_nonneg (c 0 1 + c 1 1 + c 2 1)]
  have s3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have s0 := Real.sqrt_nonneg 3
  simp only [radical]
  norm_num
  nlinarith [sq_nonneg (3 * (R - 1) - 2 * √3)]

end LeapsInBounds.Proofs.CircleInCircleBasic
