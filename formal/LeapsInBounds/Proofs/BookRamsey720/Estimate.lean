module

public import Mathlib.Analysis.Matrix.Spectrum
public import LeapsInBounds.Proofs.BookRamsey720.Basic

@[expose] public section

/-!
# A fifth-degree approximation to the sign of an eigenvalue
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset Matrix Unitary

abbrev Mat := Matrix V V ℝ

private theorem ratio (r y : ℝ) (rl : 4.47 ≤ r) (ru : r ≤ 4.473)
    (yl : 3.80 ≤ y) (yu : y ≤ 5.05) :
    |80*(y+2*r) - 3*y*(y+r)^2| ≤ 32/9*(y+r)^2 := by
  have l : 8.27 ≤ y+r := by linarith
  have u : y+r ≤ 9.523 := by linarith
  have left : 3*y*(y+r)^2 ≤ 3*5.05*(y+r)^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have right : 3*3.80*(y+r)^2 ≤ 3*y*(y+r)^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [abs_le]
  constructor
  · have a : (y+r)^2 ≤ 9.523*(y+r) := by nlinarith
    linarith only [a,u,left,rl]
  · have b := sq_nonneg (y+r-8.27)
    linarith only [b, l, right, ru]

theorem estimate (r y : ℝ) (root : r^2 = 20) (rl : 4.47 ≤ r) (ru : r ≤ 4.473)
    (yn : 0 ≤ y) (sep : |20-y^2| ≤ 11/2) :
    let z := 20 - y*y
    |3200*r - (3200*y + 80*(y*z) + 3*(y*(z*z)))| ≤ 32/9*(z*z) := by
  have ys := abs_le.mp sep
  have yl : 3.80 ≤ y := by nlinarith
  have yu : y ≤ 5.05 := by nlinarith
  dsimp only
  have a : 3200*r - (3200*y + 80*(y*(20-y*y)) + 3*(y*((20-y*y)*(20-y*y)))) =
      (y-r)^2 * (80*(y+2*r)-3*y*(y+r)^2) := by
    have b : (y-r)^2*(y+r)^2 = (20-y*y)*(20-y*y) := by
      rw [← mul_pow, show (y-r)*(y+r) = -(20-y*y) by nlinarith, neg_sq, sq]
    have c : 3200*r - 3200*y - 80*y*(20-y*y) = (y-r)^2*(80*(y+2*r)) := by
      linear_combination 80*(3*y-2*r)*root
    linear_combination c + 3*y*b
  rw [a,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (ratio r y rl ru yl yu) (sq_nonneg (y-r))).trans (le_of_eq ?_)
  rw [show (y-r)^2*(32/9*(y+r)^2) = 32/9*((y-r)*(y+r))^2 from by ring,
    show (y-r)*(y+r) = -(20-y*y) by nlinarith, neg_sq, sq]

/-- A weighted row bound on Z controls every eigenvalue of K.
The argument uses the maximum coordinate estimate from BookRamsey613.Signature. -/
theorem separation (K Z : Mat) (h : K.IsHermitian) (w : V → ℝ)
    (pos : ∀ i, 0 < w i) (hz : Z = (20:ℝ) • (1 : Mat) - K*K)
    (bound : ∀ i, ∑ j, |Z i j| * w j ≤ 11/2*w i) (j : V) :
    |20-(h.eigenvalues j)^2| ≤ 11/2 := by
  let v : V → ℝ := h.eigenvectorBasis j
  have nv : v ≠ 0 := by
    intro he
    apply h.eigenvectorBasis.orthonormal.ne_zero j
    ext i
    exact congrFun he i
  have ev : K *ᵥ v = h.eigenvalues j • v := h.mulVec_eigenvectorBasis j
  have ze : Z *ᵥ v = (20 - (h.eigenvalues j)^2) • v := by
    rw [hz, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, ev, mulVec_smul,
      ev, smul_smul, sq, sub_smul]
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |v i| / w i) univ_nonempty
  let c := |v i| / w i
  have ci : w i * c = |v i| := by dsimp [c]; field_simp [(pos i).ne']
  have cb (k) : |v k| ≤ w k * c := by
    rw [mul_comm]
    exact (div_le_iff₀ (pos k)).mp (hi k (mem_univ _))
  have cp : 0 < c := by
    by_contra! neg
    apply nv
    exact funext fun k => abs_nonpos_iff.mp ((cb k).trans
      (mul_nonpos_of_nonneg_of_nonpos (pos k).le neg))
  have vi : 0 < |v i| := ci ▸ mul_pos (pos i) cp
  apply le_of_mul_le_mul_right _ vi
  calc
    _ = |(Z *ᵥ v) i| := by rw [ze, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ ∑ k, |Z i k * v k| := abs_sum_le_sum_abs (fun k => Z i k * v k) univ
    _ ≤ (∑ k, |Z i k| * w k) * c := by
      rw [sum_mul]
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (cb k) (abs_nonneg _)
    _ ≤ (11/2*w i)*c := mul_le_mul_of_nonneg_right (bound i) cp.le
    _ = _ := by rw [mul_assoc,ci]

end LeapsInBounds.Proofs.BookRamsey720
