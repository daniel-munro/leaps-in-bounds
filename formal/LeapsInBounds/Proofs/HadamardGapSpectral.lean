module
public import LeapsInBounds.Proofs.HadamardGapEnergy
import all LeapsInBounds.Proofs.HadamardMaxdetUpper

/-!
# Converting a lower bound on the excess to a determinant bound

Use pinetail-a's spectral lemma directly, with a larger second moment.
The spectral parameters are scaled by q to avoid roots and division.
-/
namespace LeapsInBounds.Proofs.HadamardGap
open LeapsInBounds.HadamardMaxdet Matrix Finset
open LeapsInBounds.Proofs.HadamardMaxdetUpper
open scoped MatrixOrder
set_option maxHeartbeats 1900000

private theorem estimate {n : ℕ} (hn : 1 ≤ n) (M : Mat n) (hM : IsSignMatrix M)
    {p q H : ℝ} (hq : 0 < q) (hp : 0 ≤ p) (ha : p < n*q)
    (hH : H ≤ (energy M:ℝ))
    (hdelta : (n:ℝ)*(n-1)*(p^2-q^2) ≤ H*q^2) :
    q^n * (M.det:ℝ)^2 ≤ ((n:ℝ)*q+(n-1)*p) * ((n:ℝ)*q-p)^(n-1) := by
  have hA := gramReal_posSemidef M
  have hS := hA.isHermitian
  let a := (n:ℝ)*q+(n-1)*p
  let b := (n:ℝ)*q-p
  have hc : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub hn]; simp
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hab : b ≤ a := by
    dsimp only [a,b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hnn) hp]
  have hs : ∑ i, q * hS.eigenvalues i = a + ((n-1:ℕ):ℝ) * b := by
    have ht : (gramReal M).trace = ∑ i, hS.eigenvalues i := by
      simpa using hS.trace_eq_sum_eigenvalues
    rw [← Finset.mul_sum, ← ht,hc]
    simp only [Matrix.trace, Matrix.diag, gramReal_diag hM, sum_const, card_univ,
      Fintype.card_fin,nsmul_eq_mul,a,b]
    ring
  have hsq : a^2 + ((n-1:ℕ):ℝ) * b^2 ≤ ∑ i, (q * hS.eigenvalues i)^2 := by
    simp only [mul_pow]
    rw [← Finset.mul_sum, ← trace_sq_eq_sum_sq_eigenvalues (gramReal M) hS,
      trace_sq_symm (gramReal M) hS, hc]
    have t : ∑ i, ∑ j, gramReal M i j ^ 2 =
        (n:ℝ)*((n:ℝ)^2+n-1)+(energy M:ℝ) := by
      have ct := congrArg (fun x : ℤ => (x:ℝ)) (trace_energy hM)
      simp only [gramReal_apply]
      unfold corr at ct
      push_cast at ct ⊢
      exact ct
    rw [t]
    dsimp only [a,b]
    linarith [mul_le_mul_of_nonneg_right hH (sq_nonneg q)]
  have ub := prod_le_of_sum_and_sum_sq hn a b (sub_pos.mpr ha) hab
    (fun i => q * hS.eigenvalues i) (fun i => mul_nonneg hq.le (hA.eigenvalues_nonneg i)) hs hsq
  have prod : (gramReal M).det = ∏ i, hS.eigenvalues i := by
    simpa using hS.det_eq_prod_eigenvalues
  rw [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin,← prod,gramReal_det] at ub
  exact ub

public theorem from_excess {n D : ℕ} {p q H : ℤ} (hn : 1 ≤ n)
    (excess : ∀ M : Mat n, IsSignMatrix M → H ≤ energy M)
    (hq : 0 < q) (hp : 0 ≤ p) (ha : p < n*q)
    (delta : (n:ℤ)*(n-1)*(p^2-q^2) ≤ H*q^2)
    (multiple : (2:ℤ)^(n-1) ∣ (D:ℤ))
    (test : ((n:ℤ)*q+(n-1)*p) * ((n:ℤ)*q-p)^(n-1) <
      q^n * ((D:ℤ)+2^(n-1))^2) : UpperBound n D := by
  intro M hM
  have er : (q:ℝ)^n * (M.det:ℝ)^2 ≤
      ((n:ℝ)*q+(n-1)*p) * ((n:ℝ)*q-p)^(n-1) :=
    estimate (H:=(H:ℝ)) hn M hM (by exact_mod_cast hq)
      (by exact_mod_cast hp) (by exact_mod_cast ha)
      (by exact_mod_cast excess M hM) (by exact_mod_cast delta)
  have ei : q^n * M.det^2 ≤ ((n:ℤ)*q+(n-1)*p) * ((n:ℤ)*q-p)^(n-1) := by
    exact_mod_cast er
  have es : M.det^2 < ((D:ℤ)+2^(n-1))^2 :=
    lt_of_mul_lt_mul_left (ei.trans_lt test) (by positivity)
  by_contra! bad
  have dv : (2:ℤ)^(n-1) ∣ |M.det| := by
    have d := two_pow_dvd_det hn M hM
    rcases le_total M.det 0 with h|h
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr d
    · rwa [abs_of_nonneg h]
  have lb := Int.le_of_dvd (sub_pos.mpr bad) (dvd_sub dv multiple)
  have lt : (D:ℤ)+2^(n-1) ≤ |M.det| := by omega
  have lo := pow_le_pow_left₀ (by positivity) lt 2
  rw [sq_abs] at lo
  exact (not_le.mpr es) lo

end LeapsInBounds.Proofs.HadamardGap
