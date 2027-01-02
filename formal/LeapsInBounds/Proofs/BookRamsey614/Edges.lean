module

public import LeapsInBounds.Proofs.BookRamsey614.Budget

@[expose] public section

/-!
# Counting three-step walks along an edge
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

variable (h : Frame A)
include h

private theorem expansion (e : A i j = 1) :
    share A i j = (10 - loss A j) * deg A i - load A i +
      (loss A j - 5) * common A i j + (∑ u, A i u * A j u * loss A u) -
      (∑ u, A i u * common A u j) + (8 + loss A j) := by
  have t (u : V) : A i u * D A j u =
      (10 - loss A j) * A i u - A i u * loss A u +
      (loss A j - 5) * (A i u * A u j) + A i u * A j u * loss A u -
      A i u * common A u j + (if j = u then 8 + loss A j else 0) := by
    have c : common A j u = common A u j := by
      unfold common
      exact sum_congr rfl fun x _ => by rw [h.ok.symm j x,h.ok.symm x u,mul_comm]
    unfold D deficit loss
    rw [c, h.ok.symm u j]
    split_ifs with r
    · subst u
      rw [e]
      norm_num
      ring
    norm_num
    ring
  rw [share,h.weights,load,h.weights,sum_congr rfl (fun u _ => t u)]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,row]
  rfl

theorem Frame.edge (hi : loss A i = 0) (e : A i j = 1) :
    share A i j - share A j i = load A j - load A i - loss A j * (2 + D A i j) := by
  have f : A j i = 1 := (h.ok.symm _ _).trans e
  have c : common A j i = common A i j := by
    unfold common
    exact sum_congr rfl fun x _ => by rw [h.ok.symm j x,h.ok.symm x i,mul_comm]
  have mass : (∑ u, A j u * A i u * loss A u) = ∑ u, A i u * A j u * loss A u :=
    sum_congr rfl fun _ _ => by rw [mul_comm (A j _)]
  have triple : (∑ u, A j u * common A u i) = ∑ u, A i u * common A u j := by
    simp only [common,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
      rw [h.ok.symm j v,h.ok.symm v u,h.ok.symm u i]; ring
  rw [expansion h e,expansion h f,c,mass,triple,red_common h.ok i j e,D,hi]
  have di : deg A i = 18 := by unfold loss at hi; omega
  rw [di,loss]
  ring

theorem Frame.nextLoad (hi : loss A i = 0) (e : A i j = 1) :
    load A i - delta A i + 2 * loss A j ≤ load A j := by
  have t := h.edge hi e
  have v := mul_nonneg (h.small j) (deficit_nonnegative h.ok i j)
  change 0 ≤ loss A j * D A i j at v
  linarith [(h.rowShare i j).1,(h.rowShare j i).2]

theorem Frame.nextShare (hi : loss A i = 0) (e : A i j = 1)
    (hj : loss A j = 0) (sm : load A i ≤ load A j) :
    share A j i ≤ share A i j := by
  have t := h.edge hi e
  rw [hj,zero_mul] at t
  omega
end LeapsInBounds.Proofs.BookRamsey614
