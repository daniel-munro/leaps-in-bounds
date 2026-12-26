module

public import LeapsInBounds.Proofs.BookRamsey520.Base

@[expose] public section

/-!
# An integer norm identity for the minimum deficit eigenvalue
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 50
variable {A : V → V → ℤ}


def act (A : V → V → ℤ) (w : V → ℤ) (i : V) := ∑ j, A i j * w j
def action (A : V → V → ℤ) (w : V → ℤ) (i : V) := 2*act A w i + 5*w i
def size (w : V → ℤ) := ∑ i, w i ^ 2

variable (h : Avoiding 4 19 A)
include h
theorem DA_neg {w : V → ℤ} (neg : ∀ i j, 0 < D A i j → w j = -w i) (i : V) :
    (∑ j, D A i j * w j) = -4 * w i := by
  have e (j : V) : D A i j * w j = D A i j * (-w i) := by
    rcases eq_or_lt_of_le (Dnn h i j) with a|a
    · rw [← a]; ring
    · rw [neg i j a]
  rw [sum_congr rfl (fun j _ => e j),← sum_mul,Drow h]
  ring

theorem mass_zero {w : V → ℤ} (neg : ∀ i j, 0 < D A i j → w j = -w i) :
    (∑ i, w i) = 0 := by
  have eq : -4 * ∑ i, w i = 4 * ∑ i, w i := by
    calc
      _ = ∑ i, ∑ j, D A i j * w j := by simp_rw [DA_neg h neg]; rw [mul_sum]
      _ = _ := by
        rw [sum_comm,mul_sum]
        refine sum_congr rfl ?_
        intro j _
        rw [← sum_mul]
        have eq : (∑ i, D A i j) = 4 := by
          rw [sum_congr rfl (fun i _ => Dsym h i j),Drow h]
        rw [eq]
  omega

theorem act_twice {w : V → ℤ} (neg : ∀ i j, 0 < D A i j → w j = -w i) (i : V) :
    act A (act A w) i = 14*w i - 5*act A w i := by
  have eq : act A (act A w) i = ∑ j, common A i j * w j := by
    unfold act common
    simp only [mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  have row (j : V) : common A i j * w j =
      (if i=j then 10*w j else 0) + 9*w j - 5*(A i j*w j) - D A i j*w j := by
    rw [pair_eq h]; split_ifs <;> ring
  rw [eq,sum_congr rfl (fun j _ => row j)]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,DA_neg h neg,mass_zero h neg,
    sum_ite_eq,mem_univ,ite_true,act]
  ring

theorem norm_eq {w : V → ℤ} (neg : ∀ i j, 0 < D A i j → w j = -w i) :
    size (action A w) = 81 * size w := by
  have adj : (∑ i, (act A w i)^2) = ∑ i, w i * act A (act A w) i := by
    calc
      _ = ∑ i, ∑ j, (A i j * w j) * act A w i := by
        simp only [← sum_mul, pow_two]; rfl
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro i _
        change _ = w i * ∑ j, A i j * act A w j
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [h.symm j i]; ring
  have eq (i : V) : (action A w i)^2 = 81*w i^2 +
      4*((act A w i)^2 - w i * act A (act A w) i) := by
    rw [act_twice h neg]
    unfold action
    ring
  unfold size
  simp_rw [eq]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,adj]
  ring

end LeapsInBounds.Proofs.BookRamsey520
