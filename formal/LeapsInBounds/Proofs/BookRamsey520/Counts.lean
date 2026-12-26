module

public import LeapsInBounds.Proofs.BookRamsey520.Blocks
public import LeapsInBounds.Proofs.BookRamsey520.Patterns

@[expose] public section

/-!
# Bounds on the red deficit and its second moment
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 50
variable {A : V → V → ℤ}


variable (h : Avoiding 4 19 A)
include h

theorem all_D : (∑ i, ∑ j, D A i j) = 200 := by simp [Drow h]
theorem Qbounds : 200 ≤ Q A ∧ Q A ≤ 800 := by
  have lo (i j : V) : D A i j ≤ D A i j ^ 2 := by
    rcases eq_or_lt_of_le (Dnn h i j) with e|e
    · rw [← e]; norm_num
    · have v : 1 ≤ D A i j := by omega
      nlinarith
  have hi (i j : V) : D A i j ^ 2 ≤ 4*D A i j := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (Dle h i j) (Dnn h i j)
  have a := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => lo i j
  have b := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hi i j
  rw [all_D h] at a
  simp only [← mul_sum,all_D h] at b
  unfold Q; constructor <;> linarith

theorem Q_R :
    Q A + 3 * R A ≤ 800 + 12 * (endpoints A).card := by
  have line (i : V) : (∑ j, D A i j ^ 2) + 3*redRow A i ≤ 16+12*ind (endpoints A) i := by
    by_cases ei : i ∈ endpoints A
    · have pt (j : V) : D A i j ^ 2 ≤ 4*D A i j := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (Dle h i j) (Dnn h i j)
      have t := sum_le_sum (s:=univ) fun j _ => pt j
      rw [← mul_sum, Drow h] at t
      simp only [ind,ite_eq_left ei]
      linarith [red_upper h i]
    · have pt (j : V) : D A i j ^ 2 + 3*(A i j*D A i j) ≤ 4*D A i j := by
        rcases h.binary i j with e|e
        · rw [e,zero_mul,mul_zero,add_zero,sq]
          exact mul_le_mul_of_nonneg_right (Dle h i j) (Dnn h i j)
        · rcases allowed h e with d|d|d
          · norm_num [d]
          · norm_num [d,e]
          · exact (ei (ep.mpr ⟨j,e,d⟩)).elim
      have t := sum_le_sum (s:=univ) fun j _ => pt j
      rw [sum_add_distrib,← mul_sum,← mul_sum,Drow h] at t
      simp only [ind,ite_eq_right ei,redRow]
      linarith
  have t := sum_le_sum (s:=univ) fun i _ => line i
  simp only [sum_add_distrib,← mul_sum,sum_ind,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  norm_num at t
  exact t

theorem Rwhen (c : ℤ) (bound : ∀ i, i ∉ endpoints A → redRow A i ≤ c) :
    R A ≤ 50*c + (4-c)*(endpoints A).card := by
  have v (i : V) : redRow A i ≤ c+(4-c)*ind (endpoints A) i := by
    unfold ind
    split_ifs with e
    · linarith [red_upper h i]
    · linarith [bound i e]
  have t := sum_le_sum (s:=univ) fun i _ => v i
  rw [sum_add_distrib,← mul_sum,sum_ind,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  exact t

theorem main_or : R A ≤ 140 ∨ Q A + 3 * R A ≤ 920 := by
  by_cases f : (endpoints A).card ≤ 10
  · right; have := Q_R h; omega
  left
  by_cases g : (endpoints A).card ≤ 20
  · have mx (i : V) (ne : i ∉ endpoints A) : redRow A i ≤ 2 := by
      obtain ⟨t,e⟩ := red_even h i
      have lo : 11 ≤ ((endpoints A).card : ℤ) := by omega
      have c := capacity h ne
      have d := mul_le_mul_of_nonneg_right lo (red_nonneg h i)
      have u : redRow A i ≤ 3 := by linarith only [c,d]
      omega
    have := Rwhen h 2 mx
    omega
  · have mx (i : V) (ne : i ∉ endpoints A) : redRow A i ≤ 0 := by
      obtain ⟨t,e⟩ := red_even h i
      have lo : 21 ≤ ((endpoints A).card : ℤ) := by omega
      have c := capacity h ne
      have d := mul_le_mul_of_nonneg_right lo (red_nonneg h i)
      have u : redRow A i ≤ 1 := by linarith only [c,d]
      omega
    have := Rwhen h 0 mx
    have := ep_cap h
    omega

theorem Ubounds : 0 ≤ U A ∧ U A + Q A ≤ 800 := by
  constructor
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (Dnn h x y) (by have := h.binary y z; omega)) (Dnn h x z)
  have row (x y : V) : (∑ z, D A x y * A y z * D A x z) + D A x y ^ 2 ≤ 4*D A x y := by
    have pt (z : V) : D A x y * A y z * D A x z + (if y=z then D A x y ^ 2 else 0)
        ≤ D A x y * D A x z := by
      by_cases yz : y = z
      · subst z; simp [h.loopless,sq]
      rw [ite_eq_right yz,add_zero]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Dnn h x y)
        (by have := h.binary y z; omega)) (Dnn h x z)
    have t := sum_le_sum (s:=univ) fun z _ => pt z
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),← mul_sum,Drow h] at t
    linarith
  have t := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => row i j
  simp only [sum_add_distrib,← mul_sum,all_D h] at t
  exact t

end LeapsInBounds.Proofs.BookRamsey520
