module

public import LeapsInBounds.Proofs.BookRamseyRow4.RegularSign

@[expose] public section

/-!
# Regular sign estimate with a variable red page cap

Adapted from the BookRamseyRow4 files in Leaps in Bounds.
Copyright (c) 2025 Daniel Munro, distributed under the MIT License.
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Matrix Finset LeapsInBounds.Proofs.BookRamseyWeighted

open LeapsInBounds.Proofs.BookRamseyRow4.Sign
variable {N : ℕ} {r : ℤ} {A : Fin N → Fin N → ℤ}

/-- The deficit matrix over `ℝ`. -/
noncomputable def Dm (r n : ℤ) (A : Fin N → Fin N → ℤ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => (deficit r (n - 1) A i j : ℝ)

/-- `Z = 2A + aI` over `ℝ`. -/
noncomputable def Zm (a : ℤ) (A : Fin N → Fin N → ℤ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => 2 * (A i j : ℝ) + if i = j then (a : ℝ) else 0

section

variable {n k : ℤ} (h : Avoiding r (n - 1) A) (hreg : ∀ v, deg A v = k)
include h hreg

/-- The common-neighbour formula for a regular colouring. -/
theorem common_formula (i l : Fin N) :
    common A i l = (if i = l then k else 0) + r * A i l +
      (2 * k - ((N : ℤ) - 1 - n)) * (1 - A i l - if i = l then 1 else 0) - deficit r (n - 1) A i l := by
  by_cases e : i = l
  · subst e
    have hc : common A i i = deg A i := by
      unfold common deg
      apply sum_congr rfl
      intro j _
      rw [h.symm j i]
      rcases h.binary i j with hb | hb <;> simp [hb]
    rw [hc, hreg, deficit_diag h, h.loopless]
    simp
  · rcases h.binary i l with hb | hb
    · rw [blue_pair_red_common r (n - 1) i l e hb, hreg, hreg, hb, ite_eq_right e, ite_eq_right e]
      ring
    · rw [red_common h i l hb, hb, ite_eq_right e, ite_eq_right e]
      ring

omit hreg in
theorem deficit_symm (i j : Fin N) : deficit r (n - 1) A i j = deficit r (n - 1) A j i := by
  unfold deficit
  have hc : common A i j = common A j i := by
    unfold common; exact sum_congr rfl (fun l _ => by rw [h.symm i l, h.symm l j]; ring)
  rw [hc, h.symm i j]
  by_cases e : i = j
  · subst e; ring
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; ring

omit h in
theorem rowDeficit_regular (i : Fin N) : rowDeficit r (n - 1) A i = beta N r (n - 1) k := by
  rw [deficit_row_sum]
  simp only [hreg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
  have : ∑ j, A i j = k := hreg i
  rw [this]
  unfold beta
  ring

theorem Z_sq :
    Zm (2 * k - ((N : ℤ) - 1 - n) - r) A * Zm (2 * k - ((N : ℤ) - 1 - n) - r) A =
      (((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) • 1 +
      ((4 * (2 * k - ((N : ℤ) - 1 - n)) : ℤ) : ℝ) • Matrix.of (fun _ _ => (1 : ℝ)) - (4 : ℝ) • Dm r n A := by
  ext i l
  set μ : ℤ := 2 * k - ((N : ℤ) - 1 - n) with hμ
  have cf := common_formula h hreg i l
  have hc : (∑ j, (A i j : ℝ) * (A j l : ℝ)) = (common A i l : ℝ) := by
    unfold common; push_cast; rfl
  simp only [Zm, Dm, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have ex : ∀ j, (2 * (A i j : ℝ) + if i = j then ((μ - r : ℤ) : ℝ) else 0) *
      (2 * (A j l : ℝ) + if j = l then ((μ - r : ℤ) : ℝ) else 0) =
      4 * ((A i j : ℝ) * (A j l : ℝ)) + 2 * ((μ - r : ℤ) : ℝ) * (if j = l then (A i j : ℝ) else 0) +
        2 * ((μ - r : ℤ) : ℝ) * (if i = j then (A j l : ℝ) else 0) +
        ((μ - r : ℤ) : ℝ) ^ 2 * (if i = j then (if j = l then 1 else 0) else 0) := by
    intro j; split_ifs <;> ring
  rw [sum_congr rfl (fun j _ => ex j)]
  simp only [sum_add_distrib, ← mul_sum, hc, sum_ite_eq', sum_ite_eq, mem_univ, ite_true]
  rw [cf]
  have hs : (A l i : ℝ) = (A i l : ℝ) := by rw [h.symm l i]
  by_cases e : i = l
  · subst e
    simp only [ite_true, h.loopless]
    rw [hμ]; push_cast; ring
  · simp only [ite_eq_right e]
    rw [hμ]; push_cast; ring

end

/-- **The sign sum of a regular colouring.** -/
theorem regular_sign_sum {n k : ℤ} (hN : 0 < N) (h : Avoiding r (n - 1) A) (hreg : ∀ v, deg A v = k)
    (hv : 4 * beta N r (n - 1) k < (2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))))
    (c1 c2 ε : ℝ)
    (hP : ∀ y : ℝ,
      (((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) -
          4 * (beta N r (n - 1) k : ℝ) ≤ y →
        y ≤ (((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) +
          4 * (beta N r (n - 1) k : ℝ) →
        0 < Pf (((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) c1 c2 y ∧
        (1 - ε) ^ 2 * (((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) ≤
          y * Pf (((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) c1 c2 y ^ 2 ∧
        y * Pf (((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) c1 c2 y ^ 2 ≤
          (1 + ε) ^ 2 * (((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ)) :
    ∃ p : ℕ, |(2 * (p : ℝ) - (N - 1)) *
        √(((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) -
      (((Zm (2 * k - ((N : ℤ) - 1 - n) - r) A * Dm r n A ^ 0).trace -
          ((2 * k + (2 * k - ((N : ℤ) - 1 - n) - r) : ℤ) : ℝ) * (beta N r (n - 1) k : ℝ) ^ 0) +
        4 * c1 / (((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) *
          ((Zm (2 * k - ((N : ℤ) - 1 - n) - r) A * Dm r n A ^ 1).trace -
            ((2 * k + (2 * k - ((N : ℤ) - 1 - n) - r) : ℤ) : ℝ) * (beta N r (n - 1) k : ℝ) ^ 1) +
        16 * c2 / (((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) ^ 2 *
          ((Zm (2 * k - ((N : ℤ) - 1 - n) - r) A * Dm r n A ^ 2).trace -
            ((2 * k + (2 * k - ((N : ℤ) - 1 - n) - r) : ℤ) : ℝ) * (beta N r (n - 1) k : ℝ) ^ 2))| ≤
      (N - 1) * ε *
        √(((2 * k - ((N : ℤ) - 1 - n) - r) ^ 2 + 4 * (k - (2 * k - ((N : ℤ) - 1 - n))) : ℤ) : ℝ) := by
  set a : ℤ := 2 * k - ((N : ℤ) - 1 - n) - r
  apply sign_sum (m := ((4 * (2 * k - ((N : ℤ) - 1 - n)) : ℤ) : ℝ)) hN
  · -- Z symmetric
    ext i j; simp only [Zm, Matrix.transpose_apply, Matrix.of_apply]; rw [h.symm j i]
    by_cases e : i = j
    · subst e; rfl
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  · ext i j; simp only [Dm, Matrix.transpose_apply, Matrix.of_apply]; rw [deficit_symm h j i]
  · intro i j; simp only [Dm, Matrix.of_apply]; exact_mod_cast deficit_nonnegative h i j
  · -- Z 1 = (2k + a) 1
    ext i
    simp only [Zm, mulVec, dotProduct, one', Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      sum_ite_eq, mem_univ, ite_true, ← mul_sum]
    have : ∑ j, (A i j : ℝ) = (k : ℝ) := by rw [← hreg i]; unfold deg; push_cast; rfl
    rw [this]; push_cast; ring
  · ext i
    simp only [Dm, mulVec, dotProduct, one', Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    have := rowDeficit_regular (r:=r) (n:=n) hreg i
    unfold rowDeficit at this
    exact_mod_cast this
  · intro x
    rw [mulVec_mulVec, Z_sq h hreg, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct, one', mul_sum]
  · exact_mod_cast hv
  · exact hP


end LeapsInBounds.Proofs.BookRamsey520
