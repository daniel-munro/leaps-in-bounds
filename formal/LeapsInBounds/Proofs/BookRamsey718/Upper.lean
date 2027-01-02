module

public import LeapsInBounds.Proofs.BookRamsey718.Edges

@[expose] public section

/-!
# R(B₇,B₁₈) ≤ 51
-/

namespace LeapsInBounds.Proofs.BookRamsey718

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph}

variable (h : Avoiding 6 17 A) (mx : ∀ i, deg A i ≤ 22)
include h mx

theorem low_bound {j : V} (hj : deg A j ≠ 22) :
    deg A j - around A j ≤ 32 - count A := by
  by_cases a : ∃ i, deg A i = 22 ∧ A i j = 1
  · obtain ⟨i,hi,e⟩ := a
    have b := next_near h mx hi e hj
    have c : near A 22 j - around A j ≤ mass A 22 - count A := by
      rw [near,around,mass,count,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sub]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (low_le mx x)) (bit h j x)
    have := mx j
    omega
  obtain ⟨_,o,ho⟩ := max_degree h
  have z : count A ≤ mass A 22 := sum_le_sum fun x _ => low_le mx x
  have m := (price22 h mx ho).2.1
  have eq : around A j = deg A j := by
    refine sum_congr rfl fun i _ => ?_
    rcases h.binary j i with e|e
    · simp [e]
    have n : deg A i ≠ 22 := fun hi => a ⟨i,hi,flip h e⟩
    simp [low,n]
  omega

/-- Count the edges between the high and low vertices in both directions. -/
theorem cross_edges : 8*(51 - count A) ≤ count A * (32 - count A) := by
  let f (i j : V) := A i j * low A j * (1-low A i)
  have eq (i : V) : (∑ j, f i j) = 8*(1-low A i) := by
    unfold f
    rw [← sum_mul]
    by_cases hi : deg A i = 22
    · rw [show (∑ j, A i j * low A j) = 8 from (high_row h mx hi).1]
    simp [low,hi]
  have ub (j : V) : (∑ i, f i j) ≤ low A j * (32-count A) := by
    have d : (∑ i, f i j) = low A j * (deg A j - around A j) := by
      rw [deg,around,← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun i _ => by unfold f; rw [h.symm i j]; ring
    rw [d]
    by_cases hj : deg A j = 22
    · simp [low,hj]
    exact mul_le_mul_of_nonneg_left (low_bound h mx hj) (low_nn A j)
  have r := sum_le_sum (s:=univ) (fun j _ => ub j)
  rw [sum_comm,sum_congr rfl (fun i _ => eq i),← mul_sum,← sum_mul,sum_sub_distrib,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one] at r
  exact r

omit mx in
theorem impossible : False := by
  have r := cross_edges h (max_degree h).1
  nlinarith only [r,sq_nonneg (count A - 20)]

omit h mx in
open LeapsInBounds.BookRamsey in
theorem book_ramsey_7_18_upper : UpperBound 7 18 51 := by
  classical
  intro G
  by_cases hr : HasBook G 7
  · exact Or.inl hr
  right
  by_contra hb
  exact impossible (avoiding_graphMatrix (r:=6) (b:=17) (by decide) (by decide) G hr hb)
end LeapsInBounds.Proofs.BookRamsey718
