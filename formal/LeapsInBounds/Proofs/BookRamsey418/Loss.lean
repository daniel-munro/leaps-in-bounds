module

public import LeapsInBounds.Proofs.BookRamseyRow4.Retained
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Cost
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Cycles

@[expose] public section

/-!
# Degree losses in a putative colouring of order 43
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


theorem bounded (h : Avoiding 3 17 A) : ∀ v, deg A v ≤ 16 := by
  have tab : BookRamseyRow4.rowTable 18 43 16 17 [8, 10, 11, 13, 14, 16, 17] = true := by decide
  obtain ⟨u,hm,lo,hi⟩ := BookRamseyRow4.retained tab (by decide) h
  intro v
  have := hm v
  push_cast at lo hi
  omega

def clearAt (A : V → V → ℤ) (o x : V) :=
  ∀ y ∈ redCommon A o x, ∀ z ∈ redCommon A o x, A y z = 0
def clear (A : V → V → ℤ) (o : V) := ∀ x, A o x = 1 → clearAt A o x

def gap (A : V → V → ℤ) (x : V) := 16 - deg A x
def E (A : V → V → ℤ) (x : V) := max (gap A x - 1) 0
def nt (A : V → V → ℤ) (d : ℤ) (x : V) := if gap A x = d then (1 : ℤ) else 0
def ct (A : V → V → ℤ) (d : ℤ) := ∑ x, nt A d x
def high (A : V → V → ℤ) (x : V) : ℤ := if gap A x = 0 then 1 else 0
def mass (A : V → V → ℤ) := ∑ x, gap A x
def sumNbr (A : V → V → ℤ) (f : V → ℤ) (x : V) := ∑ i, A x i * f i
variable (h : Avoiding 3 17 A)
include h

omit h in
theorem row_16 (i : V) : rowDeficit 3 17 A i =
    16 - 5*gap A i - (gap A i)^2 - mass A + 2*sumNbr A (gap A) i := by
  rw [deficit_row_sum]
  simp only [mass,sumNbr,gap, mul_sub, sum_sub_distrib,← sum_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,show (∑ j, A i j) = deg A i from rfl]
  ring

theorem mass_le : mass A ≤ 36 := by
  have t := global_deficit_sum 3 17 h.symm
  have a (i : V) : beta 43 3 17 (deg A i) ≤ 16 - 19*gap A i := by
    have z := BookRamseyRow4.quad_ge (gap A i) 0
    unfold beta gap
    unfold gap at z
    norm_num at *
    linarith
  have b := sum_le_sum (s:=univ) fun i _ => a i
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have u : 0 ≤ ∑ i, rowDeficit 3 17 A i := sum_nonneg fun i _ => row_deficit_nonnegative h i
  unfold mass; omega



theorem local_slack (i : V) : 7*gap A i + (gap A i)^2 ≤ 16 + mass A := by
  have z (j : V) : A i j * gap A j + (if i=j then gap A i else 0) ≤ gap A j := by
    by_cases e : i = j
    · subst j; simp [h.loopless]
    rw [ite_eq_right e,add_zero]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (bounded h j)) (by have := h.binary i j; omega)
  have b := sum_le_sum (s:=univ) fun j _ => z j
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)] at b
  change sumNbr A (gap A) i + gap A i ≤ mass A at b
  linarith only [b,row_16 (A:=A) i,row_deficit_nonnegative h i]

theorem small_gap (i : V) : 0 ≤ gap A i ∧ gap A i ≤ 4 := by
  refine ⟨sub_nonneg.mpr (bounded h i),?_⟩
  by_contra! gt
  have x : 5 ≤ gap A i := by omega
  nlinarith only [local_slack h i,mass_le h,x,sq_nonneg (gap A i-5)]


end LeapsInBounds.Proofs.BookRamsey418
