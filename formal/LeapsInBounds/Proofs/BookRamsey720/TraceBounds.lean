module

public import LeapsInBounds.Proofs.BookRamsey720.Signature

@[expose] public section

/-!
# Bounding the two traces that contain the square of the error matrix
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset Matrix Unitary

def normRow (Z : Mat) (i : V) := ∑ j, |Z i j|

theorem trace_square (Z : Mat) (sym : ∀ i j, Z i j = Z j i)
    (size : ∑ i, (normRow Z i)^2 ≤ 960) : (Z*Z).trace ≤ 960 := by
  rw [trace]
  refine le_trans (sum_le_sum (s:=univ) ?_) size
  intro i _
  rw [diag_apply, Matrix.mul_apply, sq]
  conv_rhs => rhs; unfold normRow
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have b : |Z i j| ≤ normRow Z i := single_le_sum (fun k _ => abs_nonneg (Z i k)) (mem_univ j)
  rw [sym j i, ← sq, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right b (abs_nonneg _)

theorem trace_product (K Z : Mat) (sym : ∀ i j, Z i j = Z j i)
    (kdiag : ∀ i, 0 ≤ K i i ∧ K i i ≤ 27/11)
    (koff : ∀ i j, i ≠ j → |K i j| ≤ 6/11)
    (size : ∑ i, (normRow Z i)^2 ≤ 960) :
    -524 ≤ (K*(Z*Z)).trace ∧ (K*(Z*Z)).trace ≤ 2357 := by
  have pt (i j k : V) :
      -(6/11) * (|Z i k| * |Z i j|) ≤ Z i k * K k j * Z j i ∧
      Z i k * K k j * Z j i ≤ 27/11 * (|Z i k| * |Z i j|) := by
    rw [sym j i]
    have nn := mul_nonneg (abs_nonneg (Z i k)) (abs_nonneg (Z i j))
    by_cases e : k = j
    · subst k
      rw [← sq, sq_abs]
      constructor
      · nlinarith only [sq_nonneg (Z i j), mul_nonneg (kdiag j).1 (sq_nonneg (Z i j))]
      · nlinarith only [mul_le_mul_of_nonneg_right (kdiag j).2 (sq_nonneg (Z i j))]
    have t : |Z i k * K k j * Z i j| ≤ 6/11 * (|Z i k| * |Z i j|) := by
      rw [abs_mul, abs_mul]
      nlinarith only [mul_le_mul_of_nonneg_right (koff k j e) nn]
    obtain ⟨l,u⟩ := abs_le.mp t
    constructor <;> linarith only [l,u,nn]
  have e : (K*(Z*Z)).trace = ∑ i, ∑ j, ∑ k, Z i k * K k j * Z j i := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    simp only [trace, diag_apply, Matrix.mul_apply, sum_mul]
  have n (a : ℝ) :
      (∑ i, ∑ j, ∑ k, a * (|Z i k| * |Z i j|)) = a * ∑ i, (normRow Z i)^2 := by
    simp only [← mul_sum, ← sum_mul, normRow, sq]
  have l := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun k _ => (pt i j k).1
  have u := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun k _ => (pt i j k).2
  rw [n, ← e] at l u
  constructor <;> linarith only [l,u,size]

end LeapsInBounds.Proofs.BookRamsey720
