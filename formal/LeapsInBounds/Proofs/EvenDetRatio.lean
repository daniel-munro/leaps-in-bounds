module
public import LeapsInBounds.Proofs.EvenDetCurve

/-!
# The gap from the two large eigenvalues

Normalize the small eigenvalue to one, apply the log estimate and use
log u ≤ u - 1 on the reciprocal ratio.
-/
namespace LeapsInBounds.Proofs.EvenDet
open Finset Real
set_option maxHeartbeats 2200000

private theorem ratio {n : ℕ} {d : ℝ} (hd : 34 ≤ d) (y : Fin n → ℝ)
    {E T : ℝ} (he : 0 ≤ E) (hl : 0 ≤ T) (hg : 16/d^2 ≤ E+T)
    (hy : ∀ i, 0 < 1+d/(d-2)*y i)
    (h₁ : ∑ i, y i = 2) (h₂ : ∑ i, y i ^ 2 = 2+E)
    (h₃ : ∑ i, y i ^ 3 ≤ 2+3*E-T) :
    (∏ i, (1+d/(d-2)*y i)) ≤ 4*d/(d-2) := by
  let t := d/(d-2)
  have bo : 0 < d-2 := by linarith
  have dp : 0 < d := by linarith
  have lo : 1 ≤ t := (le_div_iff₀ bo).mpr (by linarith)
  have hi : t ≤ 17/16 := (div_le_iff₀ bo).mpr (by linarith)
  have h := gain y he hl lo hi hy h₁ h₂ h₃
  let q := ∏ i, (1+t*y i)
  have qp : 0 < q := prod_pos fun i _ => hy i
  have sp : 0 < 1+t := by linarith
  have sp2 : 0 < (1+t)^2 := pow_pos sp _
  have ident : Real.log ((1+t)^2/q) = -gap y t := by
    rw [Real.log_div sp2.ne' qp.ne',Real.log_pow]
    dsimp only [q,gap]
    rw [Real.log_prod (fun i _ => (hy i).ne')]
    push_cast
    ring
  have rhs := Real.log_le_sub_one_of_pos (div_pos sp2 qp)
  rw [ident] at rhs
  have b₁ : 1 + 8/(7*d^2) ≤ (1+t)^2/q := by
    have eq : (16:ℝ)/d^2/14 = 8/(7*d^2) := by ring
    linarith only [rhs,h,hg,eq]
  have b₂ : (1+t)^2 ≤ (1+8/(7*d^2))*(4*d/(d-2)) := by
    unfold t
    field_simp
    nlinarith
  have pos : 0 < 1+8/(7*d^2) := by positivity
  exact le_of_mul_le_mul_left (((le_div_iff₀ qp).mp b₁).trans b₂) pos

public theorem product_estimate {n : ℕ} (hn : 34 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i)
    {S K : ℝ}
    (h₁ : ∑ i, (x i - (n-2:ℝ)) = 2*(n:ℝ))
    (h₂ : ∑ i, (x i - (n-2:ℝ)) ^ 2 = S)
    (h₃ : ∑ i, (x i - (n-2:ℝ)) ^ 3 = K)
    (hc : K ≤ 2*(n:ℝ)^3 + 3*(n:ℝ)*(S-2*(n:ℝ)^2))
    (disc : (S = 2*(n:ℝ)^2 ∧ K + 16*n ≤ 2*(n:ℝ)^3) ∨ 2*(n:ℝ)^2+16 ≤ S) :
    (∏ i, x i) ≤ 4*(n:ℝ)*((n:ℝ)-2)^(n-1) := by
  let d := (n:ℝ)
  have hd : 34 ≤ d := by unfold d; exact_mod_cast hn
  have hp : 0 < d := by linarith
  have hb : 0 < d-2 := by linarith
  let y (i : Fin n) := (x i - (d-2))/d
  let E := (S-2*d^2)/d^2
  let T := (2*d^3+3*d*(S-2*d^2)-K)/d^3
  have he : 0 ≤ E := by
    apply div_nonneg _ (sq_nonneg d)
    dsimp only [d]
    rcases disc with g|g <;> linarith
  have hl : 0 ≤ T := div_nonneg (sub_nonneg.mpr hc) (by positivity)
  have hg : 16/d^2 ≤ E+T := by
    rcases disc with ⟨g,k⟩|g
    · apply le_trans _ (le_add_of_nonneg_left he)
      dsimp only [T]
      field_simp
      dsimp only [d]
      nlinarith
    · apply le_trans _ (le_add_of_nonneg_right hl)
      exact (div_le_div_iff_of_pos_right (by positivity : 0 < d^2)).mpr (by dsimp [d]; linarith)
  have cv (i : Fin n) : 1+d/(d-2)*y i = x i/(d-2) := by
    unfold y
    field_simp
    ring
  have hy (i : Fin n) : 0 < 1+d/(d-2)*y i := by rw [cv]; exact div_pos (hx i) hb
  have sd (v : Fin n → ℝ) (r : ℝ) : (∑ i, v i/r)=(∑ i, v i)/r := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  have h₁' : ∑ i, y i = 2 := by
    simp only [y,d,sd]
    rw [h₁]
    exact mul_div_cancel_right₀ 2 hp.ne'
  have h₂' : ∑ i, y i ^ 2 = 2+E := by
    simp only [y,d,div_pow,sd]
    rw [h₂]
    unfold E
    dsimp only [d] at *
    field_simp
    ring
  have h₃' : ∑ i, y i ^ 3 ≤ 2+3*E-T := by
    simp only [y,d,div_pow,sd]
    rw [h₃]
    unfold E T
    dsimp only [d] at *
    apply le_of_eq
    field_simp
    ring
  have b := ratio hd y he hl hg hy h₁' h₂' h₃'
  simp_rw [cv] at b
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin] at b
  have m := (div_le_div_iff₀ (pow_pos hb n) hb).mp b
  apply le_of_mul_le_mul_right _ hb
  convert m using 1
  change (4*d*(d-2)^(n-1))*(d-2) = _
  rw [mul_assoc,← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]

end LeapsInBounds.Proofs.EvenDet
