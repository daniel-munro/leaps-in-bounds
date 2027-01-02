module

public import LeapsInBounds.Proofs.BookRamsey720.TraceBounds
public import LeapsInBounds.Proofs.BookRamsey720.Moments

@[expose] public section

/-!
# A shifted adjacency matrix with a small square error
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Matrix Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

noncomputable section

def R (A : Graph) (i j : V) : ℝ := A i j
def a (A : Graph) (i : V) : ℝ := loss A 23 i
def slack (A : Graph) (i j : V) : ℝ := D A i j
def K (A : Graph) : Mat :=
  Matrix.of fun i j => R A i j - 6/11 + (if i=j then 3-a A i else 0)
def Z (A : Graph) : Mat :=
  Matrix.of fun i j => slack A i j - (a A i+a A j)/11 + (if i=j then 4*a A i else 0)
def weight (A : Graph) (i : V) := 1 + 2*a A i

theorem rk (A : Graph) (i j : V) :
    K A i j = R A i j - 6/11 + (if i=j then 3-a A i else 0) := rfl
theorem rz (A : Graph) (i j : V) :
    Z A i j = slack A i j - (a A i+a A j)/11 + (if i=j then 4*a A i else 0) := rfl

theorem rsum (A : Graph) (i : V) : ∑ j, R A i j = 23-a A i := by
  unfold R a loss deg
  push_cast
  ring

theorem ksum (A : Graph) (i : V) : ∑ j, K A i j = -4 - 2*a A i := by
  simp only [rk, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, rsum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem ssum (A : Graph) (i : V) : ∑ j, slack A i j = (row A i : ℝ) := by
  simp [slack, row, D, rowDeficit]

theorem a_sum (m : mass A 23 = 1) : ∑ i, a A i = 1 := by
  unfold mass at m
  unfold a
  exact_mod_cast m

theorem a_high (hi : deg A i = 23) : a A i = 0 := by simp [a,loss,hi]
theorem a_low (li : deg A i = 22) : a A i = 1 := by norm_num [a,loss,li]

theorem rproduct (A : Graph) (i j : V) :
    ∑ x, R A i x * R A x j = (common A i j:ℝ) := by
  simp only [R, common, Int.cast_sum, Int.cast_mul]

theorem slack_formula (A : Graph) (i j : V) :
    slack A i j = 12 - a A i - a A j + R A i j * (-6+a A i+a A j) -
      (common A i j:ℝ) + (if i=j then 11+a A i else 0) := by
  unfold slack R a
  rw [dform]
  push_cast
  split_ifs <;> ring

variable (h : Avoiding 6 19 A)
include h

theorem ksym (i j : V) : K A i j = K A j i := by
  by_cases e : i = j
  · rw [e]
  simp [rk, R, e, Ne.symm e, h.symm i j]

theorem zsym (i j : V) : Z A i j = Z A j i := by
  by_cases e : i = j
  · rw [e]
  simp [rz, slack, e, Ne.symm e, dsymm h i j, add_comm]

theorem ker_self : (K A).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, ksym h j i]

theorem a_square (i : V) : a A i * a A i = a A i := by
  rcases levels h i with li|hi
  · simp [a_low li]
  simp [a_high hi]

theorem kdiag (i : V) : 0 ≤ K A i i ∧ K A i i ≤ 27/11 := by
  rcases levels h i with li|hi
  · norm_num [rk, R, h.loopless, a_low li]
  norm_num [rk, R, h.loopless, a_high hi]

theorem koff (i j : V) (ne : i ≠ j) : |K A i j| ≤ 6/11 := by
  rcases h.binary i j with e|e <;> norm_num [rk, R, e, ne, abs_of_neg, abs_of_pos]

theorem ktrace (m : mass A 23 = 1) : (K A).trace = 134 := by
  simp only [Matrix.trace, diag_apply, rk, R, h.loopless, Int.cast_zero, ite_true,
    sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, a_sum m]
  norm_num

private theorem ksq (i j : V) : (K A * K A) i j =
    (common A i j:ℝ) - 6/11 * ((23-a A i)+(23-a A j)) + 55*(6/11)^2 +
    (R A i j - 6/11)*(3-a A i) + (R A i j - 6/11)*(3-a A j) +
    (if i=j then (3-a A i)*(3-a A j) else 0) := by
  have p (x : V) : K A i x * K A x j =
      R A i x * R A x j - 6/11*(R A i x + R A j x) + (6/11)^2 +
        (if i=x then (R A i j-6/11)*(3-a A i) else 0) +
        (if j=x then (R A i j-6/11)*(3-a A j) else 0) +
        (if i=x then (if i=j then (3-a A i)*(3-a A j) else 0) else 0) := by
    rw [rk, rk]
    have sy (u v : V) : R A u v = R A v u := by rw [R,R,h.symm u v]
    by_cases e : i=x
    · subst x
      by_cases f : i=j
      · subst j; simp;ring
      simp only [ite_true, ite_eq_right f, ite_eq_right (Ne.symm f),sy j i]
      ring
    by_cases f : j=x
    · subst x; simp only [ite_true, ite_eq_right e]; ring
    simp only [ite_eq_right e, ite_eq_right f, ite_eq_right (Ne.symm f), sy j x]
    ring
  rw [Matrix.mul_apply, sum_congr rfl (fun x _ => p x)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, sum_ite_eq, mem_univ, ite_true, rproduct, rsum]
  norm_num

theorem square_eq : Z A = (20:ℝ) • (1 : Mat) - K A * K A := by
  ext i j
  rw [rz, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ksq h, slack_formula]
  by_cases e : i=j
  · subst j
    simp only [ite_true]
    nlinarith only [a_square h i]
  simp only [ite_eq_right e]
  ring

end

end LeapsInBounds.Proofs.BookRamsey720
