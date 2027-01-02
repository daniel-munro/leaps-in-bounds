module

public import LeapsInBounds.Proofs.BookRamsey720.Estimate

@[expose] public section

/-!
# An odd signature strictly between 29 and 31
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset Matrix Unitary

/-- Trace the fifth-degree approximation in an orthonormal eigenbasis.
The diagonalization follows BookRamsey613.Signature. -/
theorem signature_estimate (K Z : Mat) (h : K.IsHermitian) (w : V → ℝ)
    (pos : ∀ i, 0 < w i) (hz : Z = (20:ℝ) • (1 : Mat) - K*K)
    (bound : ∀ i, ∑ j, |Z i j| * w j ≤ 11/2*w i)
    (r : ℝ) (root : r^2 = 20) (rl : 4.47 ≤ r) (ru : r ≤ 4.473) :
    ∃ n : ℕ, |3200*r*(2*n-55) - (3200*K.trace + 80*(K*Z).trace + 3*(K*(Z*Z)).trace)| ≤
      32/9*(Z*Z).trace := by
  let y := h.eigenvalues
  let z := fun i => 20 - y i*y i
  let F := conjStarAlgAut ℝ Mat h.eigenvectorUnitary
  have ky : K = F (diagonal y) := by simpa [F, y] using h.spectral_theorem
  have zz : Z = F (diagonal z) := by
    rw [hz, ky, ← map_mul, diagonal_mul_diagonal]
    have d : diagonal z = (20:ℝ) • (1 : Mat) - diagonal (fun i => y i * y i) := by
      ext i j
      by_cases e : i = j <;> simp [e, z]
    rw [d, map_sub, map_smul, map_one]
  have tm (a b : V → ℝ) : (F (diagonal a) * F (diagonal b)).trace = ∑ i, a i * b i := by
    rw [← map_mul, diagonal_mul_diagonal]
    unfold F
    rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
  have tm2 : (K * (Z * Z)).trace = ∑ i, y i * (z i * z i) := by
    rw [ky, zz, ← map_mul, diagonal_mul_diagonal, tm]
  let s := fun i => if y i ≥ 0 then (1 : ℝ) else -1
  have point (i : V) :
      |3200*r*s i - (3200*y i + 80*(y i*z i) + 3*(y i*(z i*z i)))| ≤ 32/9*(z i*z i) := by
    have sep : |20-(y i)^2| ≤ 11/2 := separation K Z h w pos hz bound i
    dsimp [s, z]
    split
    · next a =>
      rw [mul_one]
      exact estimate r (y i) root rl ru a sep
    · next a =>
      have neg : 0 ≤ -y i := by linarith
      have u := estimate r (-y i) root rl ru neg (by rwa [neg_sq])
      rw [← abs_neg]
      convert u using 2 <;> ring
  have total := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => point i)
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib] at total
  let P := univ.filter fun i => y i ≥ 0
  have cnt : ∑ i, s i = 2 * P.card - 55 := by
    have e (i : V) : s i = 2 * (if y i ≥ 0 then (1 : ℝ) else 0) - 1 := by
      unfold s
      split <;> norm_num
    simp_rw [e, sum_sub_distrib, ← mul_sum, ← sum_filter]
    simp [P, V]
  refine ⟨P.card, ?_⟩
  have t : K.trace = ∑ i, y i := by simp [y, h.trace_eq_sum_eigenvalues]
  rw [tm2, t, ky, zz, tm, tm, ← cnt]
  exact total

theorem signature (K Z : Mat) (h : K.IsHermitian) (w : V → ℝ)
    (pos : ∀ i, 0 < w i) (hz : Z = (20:ℝ) • (1 : Mat) - K*K)
    (bound : ∀ i, ∑ j, |Z i j| * w j ≤ 11/2*w i)
    (tr : K.trace = 134) (t1 : -106 ≤ (K*Z).trace ∧ (K*Z).trace ≤ 47)
    (t2 : -524 ≤ (K*(Z*Z)).trace ∧ (K*(Z*Z)).trace ≤ 2357)
    (err : (Z*Z).trace ≤ 960) : False := by
  let r := Real.sqrt 20
  have r2 : r^2 = 20 := Real.sq_sqrt (by norm_num)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have rl : 4.47 ≤ r := by nlinarith
  have rh : r ≤ 4.473 := by nlinarith
  obtain ⟨n, est⟩ := signature_estimate K Z h w pos hz bound r r2 rl rh
  rw [tr] at est
  obtain ⟨a,b⟩ := abs_le.mp est
  rcases le_or_gt n 42 with c|c
  · have e : (n : ℝ) ≤ 42 := by exact_mod_cast c
    linarith only [a, t1.1, t2.1, rh, err, mul_le_mul_of_nonneg_left e rp]
  have e : (43:ℝ) ≤ n := by exact_mod_cast (show 43 ≤ n by omega)
  linarith only [b, t1.2, t2.2, rl, err, mul_le_mul_of_nonneg_left e rp]

end LeapsInBounds.Proofs.BookRamsey720
