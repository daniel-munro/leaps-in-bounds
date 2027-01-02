module

public import LeapsInBounds.Proofs.BookRamsey518.High
public import LeapsInBounds.Proofs.BookRamsey520.Degree

@[expose] public section

/-!
# Finding a maximum-degree vertex outside all four-cliques
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


def gap (A : V → V → ℤ) (x : V) := 18 - deg A x
def E (A : V → V → ℤ) (x : V) := max (gap A x - 1) 0
def Z (A : V → V → ℤ) (x : V) : ℤ := if gap A x = 3 then 1 else 0
def high (A : V → V → ℤ) (x : V) : ℤ := if gap A x = 0 then 1 else 0
def mass (A : V → V → ℤ) := ∑ x, gap A x
def sumNbr (A : V → V → ℤ) (f : V → ℤ) (x : V) := ∑ i, A x i * f i
variable (h : Avoiding 4 17 A)
include h

theorem mass_even : Even (mass A) := by
  obtain ⟨j,ej⟩ := BookRamsey520.even_sym_sum A h.symm h.loopless
  refine ⟨414-j,?_⟩
  unfold mass gap deg
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ej]
  norm_num; ring

omit h in
theorem row_18 (i : V) : rowDeficit 4 17 A i =
    9 - 4*gap A i - (gap A i)^2 - mass A + 2*sumNbr A (gap A) i := by
  rw [deficit_row_sum]
  simp only [mass,sumNbr,gap, mul_sub, sum_sub_distrib,← sum_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,show (∑ j, A i j) = deg A i from rfl]
  ring

theorem mass_le : mass A ≤ 24 := by
  have t := global_deficit_sum 4 17 h.symm
  have a (i : V) : beta 46 4 17 (deg A i) ≤ 9 - 17*gap A i := by
    have z := BookRamseyRow4.quad_ge (gap A i) 0
    unfold beta gap
    unfold gap at z
    norm_num at *
    linarith
  have b := sum_le_sum (s:=univ) fun i _ => a i
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have u : 0 ≤ ∑ i, rowDeficit 4 17 A i := sum_nonneg fun i _ => row_deficit_nonnegative h i
  unfold mass; omega

variable (bd : ∀ i, deg A i ≤ 18)
include bd

theorem local_slack (i : V) : 6*gap A i + (gap A i)^2 ≤ 9 + mass A := by
  have z (j : V) : A i j * gap A j + (if i=j then gap A i else 0) ≤ gap A j := by
    by_cases e : i = j
    · subst j; simp [h.loopless]
    rw [ite_eq_right e,add_zero]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (bd j)) (by have := h.binary i j; omega)
  have b := sum_le_sum (s:=univ) fun j _ => z j
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)] at b
  change sumNbr A (gap A) i + gap A i ≤ mass A at b
  linarith only [b,row_18 (A:=A) i,row_deficit_nonnegative h i]

theorem small_gap (i : V) : 0 ≤ gap A i ∧ gap A i ≤ 3 := by
  refine ⟨sub_nonneg.mpr (bd i),?_⟩
  by_contra! gt
  have x : 4 ≤ gap A i := by omega
  nlinarith only [local_slack h bd i,mass_le h,x,sq_nonneg (gap A i-4)]

theorem total_ineq :
    (∑ i, high A i) = 46 - mass A + (∑ i, E A i) ∧
    (∑ i, high A i) ≤ 414 - 17*mass A - 6*(∑ i, E A i) - 6*(∑ i, Z A i) ∧
    2*(∑ i, E A i) ≤ mass A + (∑ i, Z A i) ∧
    0 ≤ (∑ i, Z A i) ∧ (mass A < 18 → (∑ i, Z A i) = 0) := by
  have eq (i : V) : high A i = 1 - gap A i + E A i := by
    have nn := (small_gap h bd i).1
    unfold high E
    split_ifs <;> omega
  have phi (i : V) : beta 46 4 17 (deg A i) =
      9 - 17*gap A i - 6*E A i - 6*Z A i := by
    have id : beta 46 4 17 (deg A i) = 9 - 14*gap A i - 3*(gap A i)^2 := by
      unfold beta gap; ring
    rw [id]
    obtain ⟨lo,hi⟩ := small_gap h bd i
    unfold E Z
    interval_cases gap A i <;> norm_num
  have lo (i : V) : high A i ≤ rowDeficit 4 17 A i := by
    have nn := row_deficit_nonnegative h i
    unfold high
    split_ifs with g
    · obtain ⟨j,v⟩ := mass_even h
      have rr := row_18 (A:=A) i
      rw [g] at rr
      norm_num at rr
      omega
    · exact nn
  have ce (i : V) : 2*E A i ≤ gap A i + Z A i := by
    obtain ⟨lo,hi⟩ := small_gap h bd i
    unfold E Z
    interval_cases gap A i <;> norm_num
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [sum_congr rfl (fun i _ => eq i),sum_add_distrib,sum_sub_distrib]
    simp [mass]
  · have b := sum_le_sum (s:=univ) (fun i _ => lo i)
    rw [global_deficit_sum _ _ h.symm,sum_congr rfl (fun i _ => phi i)] at b
    simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
    exact b
  · rw [mul_sum,mass,← sum_add_distrib]
    exact sum_le_sum fun i _ => ce i
  · exact sum_nonneg fun i _ => by unfold Z; split_ifs <;> norm_num
  · intro a
    refine sum_eq_zero fun i _ => ?_
    have ne : gap A i ≠ 3 := by
      intro t
      have u := local_slack h bd i
      rw [t] at u
      linarith
    exact ite_eq_right ne

end LeapsInBounds.Proofs.BookRamsey518
