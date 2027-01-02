module

public import LeapsInBounds.Proofs.BookRamsey718.Low

@[expose] public section

/-!
# Comparing the two counts of three-step walks along a red edge
-/

namespace LeapsInBounds.Proofs.BookRamsey718

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

def share (A : Graph) (i j : V) := ∑ u, A i u * D A j u

variable (h : Avoiding 6 17 A)
include h

theorem row_share (i j : V) : 0 ≤ share A i j ∧ share A i j ≤ row A j :=
  ⟨sum_nonneg fun x _ => mul_nonneg (nonneg h _ x) (dn h _ x),
    sum_le_sum fun x _ => mul_le_of_le_one_left (dn h _ x) (bit h _ x)⟩

private theorem expansion (e : A i j = 1) :
    share A i j = (12 - loss A 22 j) * deg A i - near A 22 i +
      (loss A 22 j - 6) * common A i j + (∑ u, A i u * A j u * loss A 22 u) -
      (∑ u, A i u * common A u j) + (10 + loss A 22 j) := by
  have t (u : V) : A i u * D A j u =
      (12 - loss A 22 j) * A i u - A i u * loss A 22 u +
      (loss A 22 j - 6) * (A i u * A u j) + A i u * A j u * loss A 22 u -
      A i u * common A u j + (if j = u then 10 + loss A 22 j else 0) := by
    have c : common A j u = common A u j := by
      unfold common
      exact sum_congr rfl fun x _ => by rw [h.symm j x,h.symm x u,mul_comm]
    unfold D deficit loss
    rw [c, h.symm u j]
    split_ifs with r
    · subst u
      rw [e]
      norm_num
      ring
    norm_num
    ring
  rw [share,near,sum_congr rfl (fun u _ => t u)]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true]
  rfl

theorem edge (hi : loss A 22 i = 0) (e : A i j = 1) :
    share A i j - share A j i = near A 22 j - near A 22 i - loss A 22 j * (3 + D A i j) := by
  have f : A j i = 1 := (h.symm _ _).trans e
  have c : common A j i = common A i j := by
    unfold common
    exact sum_congr rfl fun x _ => by rw [h.symm j x,h.symm x i,mul_comm]
  have mass : (∑ u, A j u * A i u * loss A 22 u) = ∑ u, A i u * A j u * loss A 22 u :=
    sum_congr rfl fun _ _ => by rw [mul_comm (A j _)]
  have triple : (∑ u, A j u * common A u i) = ∑ u, A i u * common A u j := by
    simp only [common,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
      rw [h.symm j v,h.symm v u,h.symm u i]; ring
  rw [expansion h e,expansion h f,c,mass,triple,red_common h i j e,D,hi]
  have di : deg A i = 22 := by unfold loss at hi; omega
  rw [di,loss]
  ring

theorem next_near (mx : ∀ i, deg A i ≤ 22) (hi : deg A i = 22) (e : A i j = 1)
    (hj : deg A j ≠ 22) : mass A 22 - 11 ≤ near A 22 j := by
  have t := edge h (show loss A 22 i = 0 from sub_eq_zero.mpr hi.symm) e
  obtain ⟨_,a,b⟩ := high_row h mx hi
  have c : 1 ≤ loss A 22 j := by have := mx j; unfold loss; omega
  have x := mul_nonneg (show 0 ≤ loss A 22 j by omega) (dn h i j)
  linarith only [x,c,t,a,b,(row_share h i j).1,(row_share h j i).2]
end LeapsInBounds.Proofs.BookRamsey718
