module
public import LeapsInBounds.Proofs.EvenDetMoments
public import LeapsInBounds.Proofs.EvenDetTriangles
public import LeapsInBounds.Proofs.EvenDetRatio
public import LeapsInBounds.Proofs.EvenDetBalance
import all LeapsInBounds.Proofs.HadamardMaxdetUpper

/-!
# A gap in the Ehlich-Wojtas bound

For n at least 34 and congruent to two modulo four, if 2n-2 is not
a sum of two squares, the squared determinant of a sign matrix is
at most 4n times (n-2)^(n-1). The proof uses both parity partitions.
-/
namespace LeapsInBounds.Proofs.EvenDet
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
open LeapsInBounds.Proofs.HadamardMaxdetUpper
open scoped MatrixOrder
set_option maxHeartbeats 3200000

variable {n : ℕ}

private theorem shifted (M : Mat n) (h : (gramReal M).IsHermitian) :
    (∑ i, (h.eigenvalues i - (n-2:ℝ))^2) = (second M:ℝ) ∧
    (∑ i, (h.eigenvalues i - (n-2:ℝ))^3) = (third M:ℝ) := by
  let U := (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D := Matrix.diagonal (fun i => h.eigenvalues i - (n-2:ℝ))
  let B := Matrix.of fun i j => (R M i j:ℝ)
  have hu : star U * U = 1 := by simp [U]
  have hv : U * star U = 1 := by simp [U]
  have spec : gramReal M = U * Matrix.diagonal h.eigenvalues * star U := by
    simpa [U,Unitary.conjStarAlgAut_apply] using h.spectral_theorem
  have base : B = gramReal M - ((n:ℝ)-2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases eq : i=j <;> simp [B,R,corr,gramReal_apply,eq]
  have dd : D = Matrix.diagonal h.eigenvalues -
      ((n:ℝ)-2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases eq : i=j <;> simp [D,eq]
  have b : B = U * D * star U := by
    rw [base,dd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,hv,← spec]
  have op (X Y : Matrix (Fin n) (Fin n) ℝ) :
      (U*X*star U)*(U*Y*star U) = U*(X*Y)*star U := by
    calc
      _ = U*X*(star U*U)*Y*star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu]; simp only [Matrix.mul_one,Matrix.mul_assoc]
  have b₂ : (B*B).trace = ∑ i, (h.eigenvalues i - (n-2:ℝ))^2 := by
    rw [b,op,Matrix.trace_mul_cycle,hu,Matrix.one_mul]
    simp only [D,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,sq]
  have b₃ : ((B*B)*B).trace = ∑ i, (h.eigenvalues i - (n-2:ℝ))^3 := by
    rw [b,op,op,Matrix.trace_mul_cycle,hu,Matrix.one_mul]
    simp only [D,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,pow_succ,pow_zero,one_mul]
  constructor
  · rw [← b₂]
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,B,Matrix.of_apply,second]
    push_cast
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [flip M j i,sq]
  · rw [← b₃]
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,B,Matrix.of_apply,Finset.sum_mul,third]
    push_cast
    apply sum_congr rfl
    intro i _
    rw [sum_comm]

private theorem large_second (hn : 34 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (ht : ∑ i, x i = (n:ℝ)^2)
    (hs : 4*(n:ℝ)^2 ≤ ∑ i, (x i - (n-2:ℝ)) ^ 2) :
    (∏ i, x i) ≤ 4*(n:ℝ)*((n:ℝ)-2)^(n-1) := by
  have hd : (34:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n-2 := by linarith
  have e : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; simp
  have h₁ : ∑ i, x i = 3*(n:ℝ)-2+((n-1:ℕ):ℝ)*(n-2) := by rw [ht,e]; ring
  have h₂ : (3*(n:ℝ)-2)^2 + ((n-1:ℕ):ℝ)*(n-2)^2 ≤ ∑ i, x i ^ 2 := by
    have expand (i : Fin n) : (x i - (n-2:ℝ))^2 =
        x i ^ 2 - (2*((n:ℝ)-2))*x i + ((n:ℝ)-2)^2 := by ring
    simp only [expand,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,ht,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    rw [e]
    linarith
  apply (prod_le_of_sum_and_sum_sq (by omega : 1 ≤ n) (3*(n:ℝ)-2) ((n:ℝ)-2)
    pos (by linarith) x hx h₁ h₂).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg pos.le _)

public theorem improvement {n : ℕ} (hn : 34 ≤ n) (hmod : n % 4 = 2)
    (ns : ∀ u v : ℤ, u^2+v^2 ≠ 2*(n:ℤ)-2) (M : Mat n) (hm : IsSignMatrix M) :
    M.det^2 ≤ 4*(n:ℤ)*((n:ℤ)-2)^(n-1) := by
  suffices h : (M.det:ℝ)^2 ≤ 4*(n:ℝ)*((n:ℝ)-2)^(n-1) by exact_mod_cast h
  by_contra! big
  obtain ⟨s,hs⟩ := force_split (by omega) hmod M hm big
  obtain ⟨t,ht⟩ := force_split (by omega) hmod Mᵀ (transSign hm)
    (by rwa [Matrix.det_transpose])
  have a := gramReal_posSemidef M
  let h := a.isHermitian
  let x := h.eigenvalues
  have eig (i : Fin n) : 0 ≤ x i := a.eigenvalues_nonneg i
  have det : (M.det:ℝ)^2 = ∏ i, x i := by
    rw [←gramReal_det]
    simpa [x] using h.det_eq_prod_eigenvalues
  have e : ∑ i, x i = (n:ℝ)^2 := by
    have tr : (gramReal M).trace = ∑ i, x i := by simpa [x] using h.trace_eq_sum_eigenvalues
    rw [← tr]
    simp [Matrix.trace,Matrix.diag,gramReal_diag hm,sq]
  have pos : (0:ℝ) < n-2 := by
    have : (34:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have positive : ∀ i, 0 < x i := by
    intro i
    by_contra! neg
    have z := le_antisymm neg (eig i)
    have p := prod_eq_zero (s:=univ) (f:=x) (mem_univ i) z
    rw [det,p] at big
    exact (not_lt_of_ge (by positivity)) big
  apply (not_le.mpr big)
  rw [det]
  obtain ⟨s₂,s₃⟩ := shifted M h
  rcases le_total (second M) (4*(n:ℤ)^2) with low|high
  · have sum : ∑ i, (x i - (n-2:ℝ)) = 2*(n:ℝ) := by
      rw [sum_sub_distrib,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    exact product_estimate hn x positive sum s₂ s₃
      (by exact_mod_cast third_bound (by omega) hs low)
      (by exact_mod_cast discrete hs ht (by omega) ns)
  · apply large_second hn x eig e
    rw [show x = h.eigenvalues from rfl,s₂]
    exact_mod_cast high

end LeapsInBounds.Proofs.EvenDet
