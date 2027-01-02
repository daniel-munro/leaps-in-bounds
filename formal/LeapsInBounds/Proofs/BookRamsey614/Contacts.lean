module

public import LeapsInBounds.Proofs.BookRamsey614.Root

@[expose] public section

/-!
# Counting exterior contacts to a subset of the neighbourhood
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V}

open Nineteen (cdeg sqsum sq_common flipdeg)

variable (h : Root A o)
include h

theorem Root.insideBound (C : Finset V) :
    sqsum A C ≤ 10 * (C.card:ℤ)^2 + 8*C.card +
      (1 - 2*(C.card:ℤ)) * (∑ x ∈ C, loss A x) -
      5 * (∑ x ∈ C, cdeg A C x) + 2 * ∑ x ∈ C, loss A x * cdeg A C x := by
  have pt (x y : V) : common A x y ≤
      10 - loss A x - loss A y - 5*A x y + loss A x*A x y + A x y*loss A y +
        if x=y then 8+loss A x else 0 := by
    have b := deficit_nonnegative h.ok x y
    unfold deficit at b
    unfold loss
    split_ifs at * <;> norm_num at * <;> linarith
  rw [← sq_common h.ok]
  apply le_trans (sum_le_sum (s:=C) (fun x _ => sum_le_sum (s:=C) fun y _ => pt x y))
  have tt : (∑ x ∈ C, ∑ y ∈ C, A x y * loss A y) = ∑ y ∈ C, loss A y * cdeg A C y := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← sum_mul,flipdeg h.ok,mul_comm]
  have t (x : V) (hx : x ∈ C) :
      (∑ y ∈ C, (10 - loss A x - loss A y - 5*A x y + loss A x*A x y + A x y*loss A y +
         if x=y then 8+loss A x else 0)) =
      (C.card:ℤ)*(10-loss A x) - (∑ y ∈ C, loss A y) - 5*cdeg A C x + loss A x*cdeg A C x +
        (∑ y ∈ C, A x y * loss A y) + (8+loss A x) := by
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_ite_eq,
      ite_eq_left hx,cdeg]
    ring
  rw [sum_congr rfl t,sum_add_distrib,sum_add_distrib,tt]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  exact le_of_eq (by ring)

theorem Root.outsideBound (C : Finset V) (sub : C ⊆ N A o) :
    (C.card:ℤ)^2 + 65*C.card - 132 - 5 * (∑ x ∈ C, loss A x) +
      4 * (∑ x ∈ C, D A o x) + (∑ x ∈ C, cdeg A C x * (cdeg A C x - 1)) ≤ sqsum A C := by
  have ed (x : V) (hx : x ∈ C) := mem_N.mp (sub hx)
  have f : cdeg A C o = C.card := by
    rw [cdeg,sum_congr rfl ed,sum_const,nsmul_eq_mul,mul_one]
  have all : (∑ w, cdeg A C w) = (C.card:ℤ)*18 - ∑ x ∈ C, loss A x := by
    have t : (∑ w, cdeg A C w) = ∑ x ∈ C, deg A x := by
      unfold cdeg
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun w _ => h.ok.symm w x
    rw [t]
    unfold loss
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have extdeg : (∑ w, A o w * cdeg A C w) = (C.card:ℤ)*5 - ∑ x ∈ C, D A o x := by
    simp only [cdeg,mul_sum]
    rw [sum_comm]
    change (∑ x ∈ C, common A o x) = _
    rw [sum_congr rfl (fun x hx => red_common h.ok o x (ed x hx)),sum_sub_distrib,sum_const,nsmul_eq_mul]
  have pt (w : V) :
      5*cdeg A C w - 4*(A o w*cdeg A C w) - 6*(1-A o w) +
      (if w=o then (C.card:ℤ)^2-5*C.card+6 else 0) +
      (if w ∈ C then cdeg A C w*(cdeg A C w-1) else 0) ≤ cdeg A C w ^ 2 := by
    by_cases q : w = o
    · subst w
      have no : o ∉ C := fun e => h.no_loop o (sub e)
      rw [ite_eq_left rfl,ite_eq_right no,f,h.ok.loopless];linarith
    rw [ite_eq_right q]
    by_cases r : w ∈ C
    · rw [ite_eq_left r,ed _ r]; nlinarith
    rw [ite_eq_right r]
    rcases h.ok.binary o w with b|b
    · rw [b]; nlinarith [BookRamseyRow4.quad_ge (cdeg A C w) 2]
    · rw [b]; nlinarith [BookRamseyRow4.quad_ge (cdeg A C w) 0]
  have ss := sum_le_sum (s:=univ) fun w _ => pt w
  have ko : deg A o = 18 := by have e := h.ho; unfold loss at e; omega
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    ← mul_sum,all,extdeg,sum_sub_distrib,row,ko,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,sum_ite_eq',← sum_filter] at ss
  simp only [mem_univ,ite_true,filter_mem_eq_inter,univ_inter] at ss
  unfold sqsum
  norm_num at ss
  linarith only [ss]

/-- The integer lower bound on exterior contacts, with both sides collected by vertex. -/
theorem Root.contacts (C : Finset V) (sub : C ⊆ N A o) :
    (∑ x ∈ C, ((2*(C.card:ℤ) - 6 - 2*cdeg A C x)*loss A x +
      4*D A o x + cdeg A C x*(cdeg A C x+4))) ≤
    9*(C.card:ℤ)^2 - 57*C.card + 132 := by
  have t := (h.outsideBound C sub).trans (h.insideBound C)
  have p (x : V) :
      (2*(C.card:ℤ) - 6 - 2*cdeg A C x)*loss A x + 4*D A o x + cdeg A C x*(cdeg A C x+4) =
      (2*(C.card:ℤ)-6)*loss A x - 2*(loss A x*cdeg A C x) + 4*D A o x +
        5*cdeg A C x + cdeg A C x*(cdeg A C x - 1) := by ring
  simp only [p,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith only [t]
end LeapsInBounds.Proofs.BookRamsey614
