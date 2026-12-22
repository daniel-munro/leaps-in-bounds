module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic

@[expose] public section

/-!
# The rounded sign sum (textbook E134 items 2 and 3, with `E = 0`)

Let `Z, D` be real symmetric `N × N` matrices, `D ≥ 0` entrywise with row sums `h`, `Z 1 = z0 1`, and
`Z^2 = v I + m J - 4 D` with `4 h < v`. Put `T_k = tr(Z D^k) - z0 h^k` (the trace on `1⊥`). For reals `c1, c2, ε`
with `(1 - ε)^2 v ≤ y P(y)^2 ≤ (1 + ε)^2 v` and `P(y) > 0` on `[v - 4h, v + 4h]`, where
`P(y) = 1 + c1 x + c2 x^2`, `x = (v - y)/v`, `sign_sum` gives a natural number `p` (the number of positive
eigenvalues of `Z` on `1⊥`) with

  `|(2p - (N - 1)) √v - (T_0 + 4 c1 T_1 / v + 16 c2 T_2 / v^2)| ≤ (N - 1) ε √v`.

The proof diagonalises `Z - (z0/N) J` (Mathlib's orthonormal eigenbasis of a Hermitian matrix): its kernel is the
line of `1`, and on every other eigenvector `φ` with eigenvalue `λ`, `D φ = ((v - λ^2)/4) φ` with `|v - λ^2| ≤ 4h`.
The argument is due to ChatGPT (GPT-6.2) (openmathlab DI-51-4N answer §5c).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.Sign

open Matrix Finset

variable {N : ℕ}

/-- Orthonormal eigen-data of a real symmetric matrix `M`: columns `φ j`, eigenvalues `lam j`. -/
structure EigData (M : Matrix (Fin N) (Fin N) ℝ) where
  φ : Fin N → Fin N → ℝ
  lam : Fin N → ℝ
  eig : ∀ j, M *ᵥ φ j = lam j • φ j
  orth : ∀ j l, φ j ⬝ᵥ φ l = if j = l then 1 else 0
  comp : ∀ i i', ∑ j, φ j i * φ j i' = if i = i' then 1 else 0

theorem eigData_exists (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.IsSymm) : Nonempty (EigData M) := by
  have hH : M.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.eq
  let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self _
  refine ⟨⟨fun j => ⇑(hH.eigenvectorBasis j), hH.eigenvalues, fun j => hH.mulVec_eigenvectorBasis j, ?_, ?_⟩⟩
  · intro j l
    have := congrFun (congrFun h1 j) l
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
    simp only [dotProduct]
    rw [← this]
    rfl
  · intro i i'
    have := congrFun (congrFun h2 i) i'
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
    rw [← this]
    rfl

/-- The eigen-data of `eigData_exists`, with the multiplicities: `#{j : λ_j = r}` is the multiplicity of `r` as a
root of the characteristic polynomial. -/
theorem eigData_mult (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.IsSymm) :
    ∃ E : EigData M, ∀ r, ((univ.filter (fun j => E.lam j = r)).card : ℕ) = M.charpoly.rootMultiplicity r := by
  have hH : M.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.eq
  let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self _
  refine ⟨⟨fun j => ⇑(hH.eigenvectorBasis j), hH.eigenvalues, fun j => hH.mulVec_eigenvectorBasis j, ?_, ?_⟩, ?_⟩
  · intro j l
    have := congrFun (congrFun h1 j) l
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
    simp only [dotProduct]
    rw [← this]
    rfl
  · intro i i'
    have := congrFun (congrFun h2 i) i'
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
    rw [← this]
    rfl
  · intro r
    classical
    rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues, Multiset.count_map]
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr (fun j _ => eq_comm)

/-- Trace through eigen-data: if `B φ_j = q_j φ_j` for all `j`, then `tr B = Σ q_j`. -/
theorem trace_eq {M : Matrix (Fin N) (Fin N) ℝ} (E : EigData M) (B : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ)
    (hB : ∀ j, B *ᵥ E.φ j = q j • E.φ j) : B.trace = ∑ j, q j := by
  have key : ∀ i, B i i = ∑ j, E.φ j i * (B *ᵥ E.φ j) i := by
    intro i
    have : ∀ j, (B *ᵥ E.φ j) i = ∑ i', B i i' * E.φ j i' := fun j => rfl
    simp only [this, mul_sum]
    rw [sum_comm]
    have : ∀ i', ∑ j, E.φ j i * (B i i' * E.φ j i') = B i i' * (if i = i' then 1 else 0) := by
      intro i'; rw [← E.comp i i', mul_sum]; exact sum_congr rfl (fun j _ => by ring)
    simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  unfold Matrix.trace Matrix.diag
  simp only [key, hB, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  have := E.orth j j
  simp only [ite_true, dotProduct] at this
  calc ∑ i, E.φ j i * (q j * E.φ j i) = q j * ∑ i, E.φ j i * E.φ j i := by rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
    _ = q j := by rw [this, mul_one]


section Setting

variable (Z D : Matrix (Fin N) (Fin N) ℝ) (z0 h v m : ℝ)

/-- The all-ones vector. -/
def one' : Fin N → ℝ := fun _ => 1

/-- `Z - (z0/N) J`. -/
noncomputable def Mz : Matrix (Fin N) (Fin N) ℝ := Z - (z0 / N) • Matrix.of (fun _ _ => (1 : ℝ))

variable {Z D z0 h v m}

theorem sum_mulVec (hZs : Z.IsSymm) (hZ1 : Z *ᵥ one' = z0 • one') (x : Fin N → ℝ) :
    ∑ i, (Z *ᵥ x) i = z0 * ∑ i, x i := by
  have : ∑ i, (Z *ᵥ x) i = ∑ j, x j * (Z *ᵥ one') j := by
    simp only [mulVec, dotProduct, one', mul_one, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
    rw [show Z i j = Z j i from by rw [← hZs.apply j i]]; ring
  rw [this, hZ1]
  simp only [Pi.smul_apply, one', smul_eq_mul, mul_one, mul_sum]
  exact sum_congr rfl (fun j _ => by ring)

theorem Mz_mulVec (x : Fin N → ℝ) : Mz Z z0 *ᵥ x = Z *ᵥ x - (z0 / N * ∑ i, x i) • one' := by
  unfold Mz
  rw [sub_mulVec, smul_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct, one', mul_sum]

theorem Mz_one (hN : 0 < N) (hZ1 : Z *ᵥ one' = z0 • one') : Mz Z z0 *ᵥ one' = 0 := by
  rw [Mz_mulVec, hZ1]
  ext i
  simp only [one', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply]
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem Mz_symm (hZs : Z.IsSymm) : (Mz Z z0).IsSymm := by
  unfold Mz
  apply Matrix.IsSymm.sub hZs
  apply Matrix.IsSymm.smul
  ext i j; rfl

/-- `x ⬝ D x` lies between `-h |x|^2` and `h |x|^2`. -/
theorem quad_D (hDs : D.IsSymm) (hD0 : ∀ i j, 0 ≤ D i j) (hD1 : D *ᵥ one' = h • one') (x : Fin N → ℝ) :
    |x ⬝ᵥ (D *ᵥ x)| ≤ h * (x ⬝ᵥ x) := by
  have rs : ∀ i, ∑ j, D i j = h := by
    intro i; have := congrFun hD1 i; simpa [mulVec, dotProduct, one'] using this
  have cs : ∀ j, ∑ i, D i j = h := by
    intro j; rw [← rs j]; exact sum_congr rfl (fun i _ => by rw [← hDs.apply i j])
  have e : x ⬝ᵥ (D *ᵥ x) = ∑ i, ∑ j, D i j * (x i * x j) := by
    simp only [dotProduct, mulVec, mul_sum]; exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  have hx : h * (x ⬝ᵥ x) = ∑ i, ∑ j, D i j * ((x i ^ 2 + x j ^ 2) / 2) := by
    have a : ∑ i, ∑ j, D i j * (x i ^ 2) = h * ∑ i, x i ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl (fun i _ => by rw [← sum_mul, rs i, mul_comm])
    have b : ∑ i, ∑ j, D i j * (x j ^ 2) = h * ∑ j, x j ^ 2 := by
      rw [sum_comm, mul_sum]; exact sum_congr rfl (fun j _ => by rw [← sum_mul, cs j, mul_comm])
    have : ∑ i, ∑ j, D i j * ((x i ^ 2 + x j ^ 2) / 2) =
        (∑ i, ∑ j, D i j * (x i ^ 2) + ∑ i, ∑ j, D i j * (x j ^ 2)) / 2 := by
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl (fun i _ => by rw [← sum_add_distrib, sum_div]; exact sum_congr rfl (fun j _ => by ring))
    rw [this, a, b]; simp only [dotProduct, pow_two]; ring
  rw [e, hx, abs_le]
  constructor
  · rw [neg_le, ← sum_neg_distrib]
    apply sum_le_sum; intro i _; rw [← sum_neg_distrib]; apply sum_le_sum; intro j _
    have := hD0 i j; nlinarith [sq_nonneg (x i + x j)]
  · apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
    have := hD0 i j; nlinarith [sq_nonneg (x i - x j)]


section Eig

set_option linter.unusedSectionVars false

variable (hN : 0 < N) (hZs : Z.IsSymm) (hDs : D.IsSymm) (hD0 : ∀ i j, 0 ≤ D i j)
  (hZ1 : Z *ᵥ one' = z0 • one') (hD1 : D *ᵥ one' = h • one')
  (hZZ : ∀ x, Z *ᵥ (Z *ᵥ x) = v • x + (m * ∑ i, x i) • one' - (4 : ℝ) • (D *ᵥ x)) (hv : 4 * h < v)
  (E : EigData (Mz Z z0))
include hN hZs hDs hD0 hZ1 hD1 hZZ hv

/-- A vector with zero sum that `Z` kills is zero. -/
theorem ker_zero {w : Fin N → ℝ} (hw : ∑ i, w i = 0) (hZw : Z *ᵥ w = 0) : w = 0 := by
  have e := hZZ w
  rw [hZw, mulVec_zero, hw, mul_zero, zero_smul, add_zero] at e
  have q := congrArg (fun y => w ⬝ᵥ y) e
  simp only [dotProduct_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul] at q
  have b := quad_D hDs hD0 hD1 w
  have nn : 0 ≤ w ⬝ᵥ w := by simp only [dotProduct]; exact sum_nonneg (fun i _ => mul_self_nonneg _)
  have h0 : 0 ≤ h := by
    have := congrFun hD1 ⟨0, hN⟩
    simp only [mulVec, dotProduct, one', mul_one, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact sum_nonneg (fun j _ => hD0 _ _)
  have : w ⬝ᵥ w = 0 := by
    rw [abs_le] at b
    nlinarith
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (w j))).mp (by simpa [dotProduct] using this) i
    (mem_univ i)
  simpa using this

theorem eig_sum_zero (j : Fin N) (hl : E.lam j ≠ 0) : ∑ i, E.φ j i = 0 := by
  have h0 : Mz Z z0 *ᵥ one' = (0 : ℝ) • one' := by rw [zero_smul]; exact Mz_one hN hZ1
  have s := sum_mulVec (Mz_symm (z0 := z0) hZs) h0 (E.φ j)
  rw [E.eig j] at s
  simp only [Pi.smul_apply, smul_eq_mul, zero_mul, ← mul_sum] at s
  rcases mul_eq_zero.mp s with h' | h'
  · exact absurd h' hl
  · exact h'

theorem eig_Z (j : Fin N) (hl : E.lam j ≠ 0) : Z *ᵥ E.φ j = E.lam j • E.φ j := by
  have := E.eig j
  rw [Mz_mulVec, eig_sum_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl, mul_zero, zero_smul, sub_zero] at this
  exact this

theorem eig_D (j : Fin N) (hl : E.lam j ≠ 0) : D *ᵥ E.φ j = ((v - E.lam j ^ 2) / 4) • E.φ j := by
  have e := hZZ (E.φ j)
  rw [eig_Z hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl, mulVec_smul, eig_Z hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl,
    eig_sum_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl, mul_zero, zero_smul, add_zero, smul_smul] at e
  ext i
  have := congrFun e i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
  linarith

theorem eig_range (j : Fin N) (hl : E.lam j ≠ 0) : v - 4 * h ≤ E.lam j ^ 2 ∧ E.lam j ^ 2 ≤ v + 4 * h := by
  have b := quad_D hDs hD0 hD1 (E.φ j)
  rw [eig_D hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl, dotProduct_smul, E.orth j j, ite_eq_left rfl, smul_eq_mul, mul_one,
    mul_one, abs_le] at b
  constructor <;> linarith [b.1, b.2]

/-- An eigenvector of eigenvalue `0` is a multiple of the all-ones vector. -/
theorem eig_zero (j : Fin N) (hl : E.lam j = 0) : E.φ j = ((∑ i, E.φ j i) / N) • one' := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  set s := (∑ i, E.φ j i) / N
  have hw : ∑ i, ((E.φ j - s • one' : Fin N → ℝ) i) = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, one', smul_eq_mul, mul_one, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [s]; field_simp; ring
  have hM : Mz Z z0 *ᵥ (E.φ j - s • one') = 0 := by
    rw [mulVec_sub, mulVec_smul, Mz_one hN hZ1, E.eig j, hl, zero_smul, smul_zero, sub_zero]
  rw [Mz_mulVec, hw, mul_zero, zero_smul, sub_zero] at hM
  have := ker_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv hw hM
  exact sub_eq_zero.mp this

theorem eig_zero_sq (j : Fin N) (hl : E.lam j = 0) : (N : ℝ) * ((∑ i, E.φ j i) / N) ^ 2 = 1 := by
  have o := E.orth j j
  rw [ite_eq_left rfl] at o
  have e := eig_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl
  rw [e] at o
  simp only [dotProduct, Pi.smul_apply, one', smul_eq_mul, mul_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at o
  linarith [o]

/-- Exactly one eigenvalue is `0`. -/
theorem card_zero : (univ.filter (fun j => E.lam j = 0)).card = 1 := by
  rw [card_eq_one]
  -- existence
  have ex : ∃ j, E.lam j = 0 := by
    by_contra hno
    push Not at hno
    have c := E.comp ⟨0, hN⟩ ⟨0, hN⟩
    rw [ite_eq_left rfl] at c
    have : ∀ i' : Fin N, ∑ j, E.φ j ⟨0, hN⟩ * E.φ j i' = if (⟨0, hN⟩ : Fin N) = i' then 1 else 0 := E.comp _
    have s := congrArg (fun f => ∑ i', f i') (funext this)
    simp only [sum_ite_eq, mem_univ, ite_true] at s
    rw [sum_comm] at s
    simp only [← mul_sum, eig_sum_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E _ (hno _), mul_zero, sum_const_zero] at s
    norm_num at s
  obtain ⟨j, hj⟩ := ex
  refine ⟨j, ?_⟩
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hl
    by_contra hne
    have o := E.orth j l
    rw [ite_eq_right (Ne.symm hne)] at o
    rw [eig_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hj, eig_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E l hl] at o
    simp only [dotProduct, Pi.smul_apply, one', smul_eq_mul, mul_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at o
    have A := eig_zero_sq hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hj
    have B := eig_zero_sq hN hZs hDs hD0 hZ1 hD1 hZZ hv E l hl
    set a := (∑ i, E.φ j i) / N
    set b := (∑ i, E.φ l i) / N
    have hab : (N : ℝ) * (a * b) = 0 := by linear_combination o
    have : ((N : ℝ) * (a * b)) ^ 2 = ((N : ℝ) * a ^ 2) * ((N : ℝ) * b ^ 2) := by ring
    rw [hab, A, B] at this
    norm_num at this
  · rintro rfl; exact hj

/-- `tr(Z D^k) = z0 h^k + Σ_j λ_j δ_j^k` with `δ_j = (v - λ_j^2)/4`. -/
theorem trace_ZD (k : ℕ) : (Z * D ^ k).trace = z0 * h ^ k + ∑ j, E.lam j * ((v - E.lam j ^ 2) / 4) ^ k := by
  have hB : ∀ j, (Z * D ^ k) *ᵥ E.φ j =
      (if E.lam j = 0 then z0 * h ^ k else E.lam j * ((v - E.lam j ^ 2) / 4) ^ k) • E.φ j := by
    intro j
    have pw : ∀ (x : Fin N → ℝ) (c : ℝ), D *ᵥ x = c • x → ∀ k : ℕ, D ^ k *ᵥ x = c ^ k • x := by
      intro x c hx k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, hx, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    rw [← mulVec_mulVec]
    split_ifs with hl
    · rw [eig_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl, mulVec_smul, mulVec_smul, pw _ _ hD1 k, mulVec_smul, hZ1,
        smul_smul, smul_smul, smul_smul]
      congr 1; ring
    · rw [pw _ _ (eig_D hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl) k, mulVec_smul,
        eig_Z hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl, smul_smul]
      congr 1; ring
  rw [trace_eq E _ _ hB]
  have split : ∀ j, (if E.lam j = 0 then z0 * h ^ k else E.lam j * ((v - E.lam j ^ 2) / 4) ^ k) =
      (if E.lam j = 0 then z0 * h ^ k else 0) + E.lam j * ((v - E.lam j ^ 2) / 4) ^ k := by
    intro j; split_ifs with hl
    · rw [hl]; ring
    · ring
  rw [sum_congr rfl (fun j _ => split j), sum_add_distrib, ← sum_filter, sum_const,
    card_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E, one_smul]

end Eig

/-- The polynomial `1 + c1 x + c2 x^2` at `x = (v - y)/v`. -/
noncomputable def Pf (v c1 c2 y : ℝ) : ℝ := 1 + c1 * ((v - y) / v) + c2 * ((v - y) / v) ^ 2

/-- The per-eigenvalue error: `|sign(λ) √v - λ P(λ^2)| ≤ ε √v` when `λ ≠ 0` and `λ^2` is in the range. -/
theorem eig_err (v c1 c2 ε l : ℝ) (hv : 0 < v) (hl : l ≠ 0)
    (hP : 0 < Pf v c1 c2 (l ^ 2) ∧ (1 - ε) ^ 2 * v ≤ l ^ 2 * Pf v c1 c2 (l ^ 2) ^ 2 ∧
      l ^ 2 * Pf v c1 c2 (l ^ 2) ^ 2 ≤ (1 + ε) ^ 2 * v) :
    |((if 0 < l then 2 else 0) - 1) * √v - l * Pf v c1 c2 (l ^ 2)| ≤ ε * √v := by
  obtain ⟨p0, lo, hi⟩ := hP
  have sv : √v ^ 2 = v := Real.sq_sqrt hv.le
  have s0 : 0 ≤ √v := Real.sqrt_nonneg v
  set P := Pf v c1 c2 (l ^ 2)
  have g2 : (l * P) ^ 2 = l ^ 2 * P ^ 2 := by ring
  rcases lt_or_gt_of_ne hl with hn | hp
  · rw [ite_eq_right (by linarith)]
    have g0 : 0 < -(l * P) := by nlinarith
    have up : -(l * P) ≤ (1 + ε) * √v := by
      by_contra hc; push Not at hc
      have : ((1 + ε) * √v) ^ 2 < (-(l * P)) ^ 2 := by
        apply pow_lt_pow_left₀ hc (by nlinarith) (by norm_num)
      nlinarith
    have dn : (1 - ε) * √v ≤ -(l * P) := by
      by_contra hc; push Not at hc
      have : (-(l * P)) ^ 2 < ((1 - ε) * √v) ^ 2 := by
        apply pow_lt_pow_left₀ hc g0.le (by norm_num)
      nlinarith
    rw [abs_le]; constructor <;> nlinarith
  · rw [ite_eq_left hp]
    have g0 : 0 < l * P := by positivity
    have up : l * P ≤ (1 + ε) * √v := by
      by_contra hc; push Not at hc
      have : ((1 + ε) * √v) ^ 2 < (l * P) ^ 2 := by
        apply pow_lt_pow_left₀ hc (by nlinarith) (by norm_num)
      nlinarith
    have dn : (1 - ε) * √v ≤ l * P := by
      by_contra hc; push Not at hc
      have : (l * P) ^ 2 < ((1 - ε) * √v) ^ 2 := by
        apply pow_lt_pow_left₀ hc g0.le (by norm_num)
      nlinarith
    rw [abs_le]; constructor <;> nlinarith

/-- **The rounded sign sum** (E134 items 2, 3 with `E = 0`). `T_k = tr(Z D^k) - z0 h^k`. -/
theorem sign_sum (hN : 0 < N) (hZs : Z.IsSymm) (hDs : D.IsSymm) (hD0 : ∀ i j, 0 ≤ D i j)
    (hZ1 : Z *ᵥ one' = z0 • one') (hD1 : D *ᵥ one' = h • one')
    (hZZ : ∀ x, Z *ᵥ (Z *ᵥ x) = v • x + (m * ∑ i, x i) • one' - (4 : ℝ) • (D *ᵥ x)) (hv : 4 * h < v)
    (c1 c2 ε : ℝ)
    (hP : ∀ y, v - 4 * h ≤ y → y ≤ v + 4 * h →
      0 < Pf v c1 c2 y ∧ (1 - ε) ^ 2 * v ≤ y * Pf v c1 c2 y ^ 2 ∧ y * Pf v c1 c2 y ^ 2 ≤ (1 + ε) ^ 2 * v) :
    ∃ p : ℕ, |(2 * (p : ℝ) - (N - 1)) * √v -
      (((Z * D ^ 0).trace - z0 * h ^ 0) + 4 * c1 / v * ((Z * D ^ 1).trace - z0 * h ^ 1) +
        16 * c2 / v ^ 2 * ((Z * D ^ 2).trace - z0 * h ^ 2))| ≤ (N - 1) * ε * √v := by
  obtain ⟨E⟩ := eigData_exists (Mz Z z0) (Mz_symm hZs)
  have h0 : 0 ≤ h := by
    have := congrFun hD1 ⟨0, hN⟩
    simp only [mulVec, dotProduct, one', mul_one, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact sum_nonneg (fun j _ => hD0 _ _)
  have v0 : 0 < v := by linarith
  have tr := fun k => trace_ZD (m := m) hN hZs hDs hD0 hZ1 hD1 hZZ hv E k
  refine ⟨(univ.filter (fun j => 0 < E.lam j)).card, ?_⟩
  have eL : ((Z * D ^ 0).trace - z0 * h ^ 0) + 4 * c1 / v * ((Z * D ^ 1).trace - z0 * h ^ 1) +
      16 * c2 / v ^ 2 * ((Z * D ^ 2).trace - z0 * h ^ 2) = ∑ j, E.lam j * Pf v c1 c2 (E.lam j ^ 2) := by
    rw [tr 0, tr 1, tr 2]
    simp only [add_sub_cancel_left, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    unfold Pf; field_simp; ring
  have eS : 2 * ((univ.filter (fun j => 0 < E.lam j)).card : ℝ) - (N - 1) =
      ∑ j, ((if 0 < E.lam j then 2 else 0) - (if E.lam j = 0 then 0 else 1)) := by
    rw [sum_sub_distrib]
    have a : ∑ j, (if 0 < E.lam j then (2 : ℝ) else 0) = 2 * (univ.filter (fun j => 0 < E.lam j)).card := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    have b : ∑ j, (if E.lam j = 0 then (0 : ℝ) else 1) = N - 1 := by
      have : ∀ j, (if E.lam j = 0 then (0 : ℝ) else 1) = 1 - (if E.lam j = 0 then 1 else 0) := by
        intro j; split_ifs <;> norm_num
      rw [sum_congr rfl (fun j _ => this j), sum_sub_distrib, ← sum_filter, sum_const, sum_const,
        card_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E]
      simp
    rw [a, b]
  rw [eL, eS, sum_mul, ← sum_sub_distrib]
  have bound : ∀ j, |((if 0 < E.lam j then 2 else 0) - (if E.lam j = 0 then 0 else 1)) * √v -
      E.lam j * Pf v c1 c2 (E.lam j ^ 2)| ≤ (if E.lam j = 0 then 0 else 1) * (ε * √v) := by
    intro j
    by_cases hl : E.lam j = 0
    · rw [ite_eq_left hl, hl]; simp
    · rw [ite_eq_right hl, one_mul]
      have r := eig_range hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl
      have := eig_err v c1 c2 ε (E.lam j) v0 hl (hP _ r.1 r.2)
      simpa only [ite_eq_right hl] using this
  calc _ ≤ ∑ j, |((if 0 < E.lam j then 2 else 0) - (if E.lam j = 0 then 0 else 1)) * √v -
        E.lam j * Pf v c1 c2 (E.lam j ^ 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (if E.lam j = 0 then 0 else 1) * (ε * √v) := sum_le_sum (fun j _ => bound j)
    _ = (N - 1) * ε * √v := by
      rw [← sum_mul]
      have : ∀ j, (if E.lam j = 0 then (0 : ℝ) else 1) = 1 - (if E.lam j = 0 then 1 else 0) := by
        intro j; split_ifs <;> norm_num
      rw [sum_congr rfl (fun j _ => this j), sum_sub_distrib, ← sum_filter, sum_const, sum_const,
        card_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E]
      simp; ring

end Setting

end LeapsInBounds.Proofs.BookRamseyRow4.Sign
