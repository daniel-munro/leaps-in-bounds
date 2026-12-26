module

public import LeapsInBounds.Proofs.BookRamsey520.Counts

@[expose] public section

/-!
# The first three traces of the regular signed matrix
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 50
variable {A : V → V → ℤ}


variable (h : Avoiding 4 19 A)
include h

theorem trace0 : (Zm 5 A * Dm 4 20 A ^ 0).trace = 250 := by
  simp only [pow_zero, Matrix.mul_one, Matrix.trace, Matrix.diag, Zm, Matrix.of_apply, h.loopless, ite_true]
  norm_num

theorem trace1 : (Zm 5 A * Dm 4 20 A ^ 1).trace = 2 * (R A : ℝ) := by
  rw [pow_one]
  unfold Matrix.trace Matrix.diag R redRow
  push_cast
  rw [mul_sum]
  refine sum_congr rfl ?_; intro i _
  rw [Matrix.mul_apply,mul_sum]
  apply sum_congr rfl; intro j _
  change (2 * (A i j : ℝ) + if i = j then ((5:ℤ):ℝ) else 0) * (D A j i : ℝ) =
    2 * ((A i j : ℝ) * (D A i j : ℝ))
  rw [Dsym h j i]
  by_cases e : i = j
  · subst j; simp [D0 h]
  · rw [ite_eq_right e]; ring

theorem trace2 : (Zm 5 A * Dm 4 20 A ^ 2).trace = 2*(U A : ℝ) + 5*(Q A : ℝ) := by
  rw [pow_two,← Matrix.mul_assoc,Matrix.trace_mul_comm]
  unfold Matrix.trace Matrix.diag U Q
  push_cast
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [Matrix.mul_apply,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro j _
  rw [Matrix.mul_apply]
  change (D A i j:ℝ) *
    (∑ k, (2*(A j k:ℝ) + if j = k then ((5:ℤ):ℝ) else 0) * (D A k i:ℝ)) =
      2 * (∑ k, (D A i j:ℝ) * (A j k:ℝ) * (D A i k:ℝ)) + 5*(D A i j:ℝ)^2
  have pt (k : V) :
      (D A i j:ℝ) * ((2*(A j k:ℝ) + if j=k then ((5:ℤ):ℝ) else 0) * (D A k i:ℝ)) =
        2*((D A i j:ℝ)*(A j k:ℝ)*(D A i k:ℝ)) + if j=k then 5*(D A i j:ℝ)^2 else 0 := by
    rw [Dsym h k i]
    split_ifs with e
    · subst k; push_cast; ring
    · ring
  rw [mul_sum,sum_congr rfl (fun k _ => pt k),sum_add_distrib,← mul_sum,sum_ite_eq,ite_eq_left (mem_univ _)]

end LeapsInBounds.Proofs.BookRamsey520
