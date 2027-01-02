module

public import LeapsInBounds.Proofs.BookRamsey720.One

@[expose] public section

/-!
# The trace linear in the slack matrix
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Matrix Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

noncomputable section

variable (h : Avoiding 6 19 A) (m : mass A 23 = 1)
include h m

private theorem entry (i j : V) :
    K A i j * Z A j i =
    (A i j:ℝ) * slack A i j - (6/11)*slack A i j +
    (if i=j then 64/11*a A i else 0) -
    (a A i*K A i j+a A j*K A j i)/11 := by
  rw [zsym h j i, ksym h j i, rz, rk]
  by_cases e : i=j
  · subst j
    rcases levels h i with li|hi
    · simp [R, h.loopless, one_tight h m li, a_low li]; ring
    simp [R, h.loopless, slack, dd h, a_high hi]
  simp only [ite_eq_right e, R]
  ring

omit m in
private theorem correction (i : V) :
    ∑ j, a A i*K A i j = -6*a A i := by
  rw [← mul_sum, ksum]
  nlinarith only [a_square h i]

theorem linear_trace :
    -106 ≤ (K A * Z A).trace ∧ (K A * Z A).trace ≤ 47 := by
  have t (i : V) : ∑ j, (A i j:ℝ) * slack A i j = (spent A i:ℝ) := by
    simp only [spent,slack,Int.cast_sum,Int.cast_mul]
  have s : ∑ i, ∑ j, a A j*K A j i = -6 := by
    rw [sum_comm]
    simp only [correction h, ← mul_sum, a_sum m, mul_one]
  have e : (K A * Z A).trace = (∑ i, (spent A i:ℝ)) - (6/11)*(∑ i, (row A i:ℝ)) +
      64/11 - (-6-6)/11 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, entry h m, sum_add_distrib,
      sum_sub_distrib, ← sum_div, sum_ite_eq, mem_univ, ite_true, t]
    rw [s]
    simp only [correction h, ssum, ← mul_sum, a_sum m]
    ring
  obtain ⟨a,b,c⟩ := sums h m
  rw [← Int.cast_sum, ← Int.cast_sum, a] at e
  have lo : (0:ℝ) ≤ ↑(∑ i, spent A i) := by exact_mod_cast b
  have hi : (↑(∑ i, spent A i):ℝ) ≤ 152 := by exact_mod_cast c
  norm_num only [Int.cast_ofNat] at e
  constructor <;> linarith only [e,lo,hi]

theorem one : False :=
  signature (K A) (Z A) (ker_self h) (weight A) (weight_pos h) (square_eq h)
    (weighted_row h m) (ktrace h m) (linear_trace h m)
    (trace_product _ _ (zsym h) (kdiag h) (koff h) (norm_size h m))
    (trace_square _ (zsym h) (norm_size h m))

end

end LeapsInBounds.Proofs.BookRamsey720
