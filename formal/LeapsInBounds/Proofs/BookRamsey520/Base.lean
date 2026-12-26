module

public import LeapsInBounds.Proofs.BookRamsey520.Degree
public import LeapsInBounds.Proofs.BookRamsey520.Sign
public import LeapsInBounds.Proofs.BookRamseyRow4.RedDeficit

@[expose] public section

/-!
# Commuting page deficits in a 19-regular counterexample
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 50
variable {A : V → V → ℤ}


open LeapsInBounds.Proofs.BookRamseyRow4 (triAt six_dvd_tri triAt_even)
def D (A : V → V → ℤ) := deficit 4 19 A
def redRow (A : V → V → ℤ) (x : V) := ∑ y, A x y * D A x y
def R (A : V → V → ℤ) := ∑ x, redRow A x
def Q (A : V → V → ℤ) := ∑ x, ∑ y, D A x y ^ 2
def U (A : V → V → ℤ) := ∑ x, ∑ y, ∑ z, D A x y * A y z * D A x z
def endpoints (A : V → V → ℤ) := univ.filter (fun x => ∃ y, A x y = 1 ∧ D A x y = 4)
def ones (A : V → V → ℤ) (x : V) := univ.filter (fun y => A x y = 1 ∧ D A x y = 1)
@[simp] theorem ep {x : V} : x ∈ endpoints A ↔ ∃ y, A x y = 1 ∧ D A x y = 4 := by simp [endpoints]
@[simp] theorem one_mem {x y : V} : y ∈ ones A x ↔ A x y = 1 ∧ D A x y = 1 := by simp [ones]
variable (h : Avoiding 4 19 A)
include h

theorem Arow (i : V) : (∑ j, A i j) = 19 := regular h i
theorem Drow (i : V) : (∑ j, D A i j) = 4 := by
  have t := rowDeficit_regular (n:=20) (r:=4) (regular h) i
  norm_num [beta] at t
  exact t
theorem Dsym (i j : V) : D A i j = D A j i := deficit_symm (n:=20) h i j
theorem D0 (i : V) : D A i i = 0 := deficit_diag h i
theorem Dnn (i j : V) : 0 ≤ D A i j := deficit_nonnegative h i j
theorem Dle (i j : V) : D A i j ≤ 4 := by
  rw [← Drow h i]
  exact single_le_sum (f:=D A i) (fun k _ => Dnn h i k) (mem_univ j)

theorem pair_eq (x y : V) :
    common A x y = (if x = y then 10 else 0) + 9 - 5*A x y - D A x y := by
  have t := common_formula (n:=20) h (regular h) x y
  norm_num at t
  unfold D
  rw [t]
  split_ifs <;> ring

theorem codeg (x y : V) :
    (∑ z, A x z * A y z) = (if x = y then 10 else 0) + 9 - 5*A x y - D A x y := by
  rw [← pair_eq h]
  exact sum_congr rfl (fun z _ => by rw [h.symm y z])

theorem Dformula (i j : V) :
    D A i j = (if i = j then 10 else 0) + 9 - 5*A i j - ∑ z, A i z * A j z := by
  rw [codeg h]
  ring

theorem commute (x y : V) : (∑ z, A x z * D A y z) = ∑ z, A y z * D A x z := by
  have ex (a b : V) : (∑ z, A a z * D A b z) =
      A a b * 10 + 19 * 9 - 5*(∑ z, A a z * A b z) -
      ∑ z, ∑ j, A a z * A b j * A z j := by
    have pt (z : V) : A a z * D A b z =
        (if b = z then A a z * 10 else 0) + A a z * 9 -
        5*(A a z * A b z) - ∑ j, A a z * A b j * A z j := by
      rw [Dformula h]
      have eq : A a z * (∑ j, A b j * A z j) = ∑ j, A a z * A b j * A z j := by
        simp only [mul_sum,mul_assoc]
      rw [← eq]
      split_ifs <;> ring
    rw [sum_congr rfl (fun z _ => pt z)]
    simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← sum_mul,← mul_sum,Arow h]
  rw [ex,ex,h.symm x y]
  congr 1
  · congr 2
    exact sum_congr rfl fun z _ => mul_comm _ _
  · rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by rw [h.symm j z]; ring

theorem isolate {x y : V} (hxy : D A x y = 4) (z : V) (hne : z ≠ y) : D A x z = 0 := by
  have b := pair_lower univ (D A x) (Dnn h x) (mem_univ z) (mem_univ y) hne
  linarith only [b,Drow h x,hxy,Dnn h x z]

theorem Dsingle {x y : V} (hxy : D A x y = 4) (f : V → ℤ) :
    (∑ z, f z * D A x z) = f y * 4 := by
  rw [sum_eq_single_of_mem y (mem_univ _),hxy]
  intro z _ ne
  rw [isolate h hxy z ne,mul_zero]

theorem red_eq (x : V) : redRow A x = 76 - triAt A x := by
  have pt (y : V) : A x y * D A x y = 4 * A x y - A x y * common A x y := by
    rcases h.binary x y with e | e
    · rw [e]; ring
    · rw [e,red_common h x y e]; unfold D; ring
  unfold redRow triAt
  rw [sum_congr rfl (fun y _ => pt y),sum_sub_distrib,← mul_sum,Arow h]
  norm_num
  congr 1
  funext y
  unfold common; rw [mul_sum]
  exact sum_congr rfl fun z _ => by rw [h.symm z y]; ring

theorem red_even (x : V) : Even (redRow A x) := by
  rw [red_eq h]
  exact Even.sub (by decide : Even (76:ℤ)) (triAt_even h x)
theorem red_nonneg (x : V) : 0 ≤ redRow A x :=
  sum_nonneg fun y _ => mul_nonneg (by have := h.binary x y; omega) (Dnn h x y)
theorem red_upper (x : V) : redRow A x ≤ 4 := by
  rw [← Drow h x]
  exact sum_le_sum fun y _ => mul_le_of_le_one_left (Dnn h x y) (by have := h.binary x y; omega)
theorem R_range : 2 ≤ R A ∧ R A ≤ 200 := by
  constructor
  · have nn : 0 ≤ R A := sum_nonneg fun x _ => red_nonneg h x
    obtain ⟨j,hj⟩ := six_dvd_tri h
    have eq : R A = 3800 - 6*j := by
      unfold R
      simp_rw [red_eq h]
      rw [sum_sub_distrib,hj,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
    omega
  · have := sum_le_sum (s:=univ) (fun x _ => red_upper h x)
    norm_num [R] at this ⊢
    exact this

end LeapsInBounds.Proofs.BookRamsey520
