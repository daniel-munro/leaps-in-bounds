module

public import LeapsInBounds.Proofs.BookRamsey518.Degree

@[expose] public section

/-!
# Counting two-regular induced subgraphs in one neighborhood
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


def cdeg (A : V → V → ℤ) (C : Finset V) (x : V) := ∑ y ∈ C, A x y
def tot (A : V → V → ℤ) (C : Finset V) := ∑ x ∈ C, deg A x
def sqsum (A : V → V → ℤ) (C : Finset V) := ∑ w, cdeg A C w ^ 2

variable (h : Avoiding 4 17 A)
include h
theorem flipdeg (C : Finset V) (w : V) : (∑ x ∈ C, A x w) = cdeg A C w :=
  sum_congr rfl fun x _ => h.symm x w

theorem sq_common (C : Finset V) :
    (∑ x ∈ C, ∑ y ∈ C, common A x y) = sqsum A C := by
  unfold common
  simp_rw [show ∀ x, (∑ y ∈ C, ∑ z, A x z * A z y) = ∑ z, A x z * cdeg A C z by
    intro x; rw [sum_comm]; simp only [← mul_sum,cdeg]]
  rw [sum_comm]
  unfold sqsum
  exact sum_congr rfl fun w _ => by rw [← sum_mul,flipdeg h,sq]

theorem sq_upper (C : Finset V)
    (reg : ∀ x ∈ C, cdeg A C x = 2) :
    sqsum A C ≤ (2*(C.card:ℤ)-5)*tot A C + 89*C.card - 27*(C.card:ℤ)^2 := by
  have pt (x y : V) : common A x y ≤
      deg A x + deg A y - 27 + 31*A x y - deg A x*A x y - A x y*deg A y +
        if x=y then 27-deg A x else 0 := by
    have b := deficit_nonnegative h x y
    unfold deficit at b
    norm_num at b
    split_ifs at * <;> nlinarith
  rw [← sq_common h]
  apply le_trans (sum_le_sum (s:=C) (fun x _ => sum_le_sum (s:=C) fun y _ => pt x y))
  have tt : (∑ x ∈ C, ∑ y ∈ C, A x y * deg A y) = 2 * tot A C := by
    rw [sum_comm,tot,mul_sum]
    exact sum_congr rfl fun y hy => by rw [← sum_mul,flipdeg h,reg _ hy]
  have row (x : V) (hx : x ∈ C) :
      (∑ y ∈ C, (deg A x + deg A y - 27 + 31*A x y - deg A x*A x y - A x y*deg A y +
         if x=y then 27-deg A x else 0)) =
      (C.card:ℤ)*deg A x + tot A C - (C.card:ℤ)*27 + 62 - deg A x*2 -
        (∑ y ∈ C, A x y * deg A y) + (27-deg A x) := by
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_ite_eq,
      ite_eq_left hx, show (∑ y ∈ C, A x y) = 2 from reg x hx, tot]
    ring
  rw [sum_congr rfl (fun x hx => row x hx)]
  rw [sum_add_distrib,sum_sub_distrib,tt]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul,tot]
  exact le_of_eq (by ring)

theorem sq_lower {o a : V} (C : Finset V) (ha : a ∈ C)
    (sub : ∀ x ∈ C, A o x = 1) (reg : ∀ x ∈ C, cdeg A C x = 2) (t : ℤ) (tn : 0 ≤ t) :
    tot A C + (C.card:ℤ)*((C.card:ℤ)-1) + 2*C.card + 2*t*(tot A C - 5*C.card + (4-common A o a)) -
      (45-deg A o)*t*(t+1) ≤ sqsum A C := by
  have root : cdeg A C o = C.card := by
    rw [cdeg,sum_congr rfl (fun x hx => sub x hx),sum_const,nsmul_eq_mul,mul_one]
  have extdeg : (∑ w, A o w * cdeg A C w) ≤ 4*(C.card:ℤ) - (4-common A o a) := by
    simp only [cdeg,mul_sum]
    rw [sum_comm]
    have b := single_le_sum (s:=C) (f:=fun x => 4 - common A o x)
      (fun x hx => sub_nonneg.mpr (h.red_cap o x (sub x hx))) ha
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at b
    change (∑ x ∈ C, common A o x) ≤ _
    linarith
  have all : (∑ w, cdeg A C w) = tot A C := by
    unfold cdeg
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun w _ => h.symm w x
  let tag (w : V) : ℤ := if w = o then 1 else 0
  have st : (∑ w, tag w) = 1 := by simp [tag]
  have vt : (∑ w, tag w * cdeg A C w) = (C.card:ℤ) := by simp [tag,ite_mul,root]
  have pt (w : V) :
      cdeg A C w + tag w * ((C.card:ℤ)*((C.card:ℤ)-1)) + 2 * ind C w +
        2*t*(cdeg A C w - A o w * cdeg A C w - tag w * cdeg A C w) -
        (1-A o w-tag w)*(t*(t+1)) ≤ cdeg A C w ^ 2 := by
    by_cases e : w = o
    · subst w
      have no : o ∉ C := fun u => by have := sub o u; rw [h.loopless] at this; contradiction
      simp only [tag,ind,ite_eq_left rfl,ite_eq_right no,h.loopless,root]
      exact le_of_eq (by ring)
    simp only [tag,ite_eq_right e]
    by_cases r : w ∈ C
    · rw [reg _ r,sub _ r,show ind C w = 1 by simp [ind,r]]
      exact le_of_eq (by ring)
    rw [show ind C w = 0 by simp [ind,r]]
    rcases h.binary o w with b|b
    · rw [b]; nlinarith [LeapsInBounds.Proofs.BookRamseyRow4.quad_ge (cdeg A C w) t]
    · rw [b]; nlinarith [LeapsInBounds.Proofs.BookRamseyRow4.quad_ge (cdeg A C w) 0]
  have s := sum_le_sum (s:=univ) fun w _ => pt w
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib] at s
  have row : (∑ w, A o w) = deg A o := rfl
  rw [all,← sum_mul,st,← mul_sum,sum_ind,← mul_sum,sum_sub_distrib,sum_sub_distrib,all,vt,
    ← sum_mul,sum_sub_distrib,sum_sub_distrib,st,row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  norm_num at s
  unfold sqsum
  linarith only [s,mul_le_mul_of_nonneg_left extdeg tn]

def restricted (A : V → V → ℤ) (o x : V) := 19 ≤ deg A o ∨ common A o x ≤ 3

theorem no_short {o a : V} (hk : 18 ≤ deg A o) (C : Finset V) (ha : a ∈ C)
    (sub : ∀ x ∈ C, A o x = 1) (reg : ∀ x ∈ C, cdeg A C x = 2)
    (len : C.card = 4 ∨ C.card = 5 ∧ restricted A o a) : False := by
  have t := sq_upper h C reg
  have ca := h.red_cap _ _ (sub a ha)
  rcases len with b|⟨b,c⟩
  · have l := sq_lower h C ha sub reg 1 (by decide)
    norm_num [b] at t l
    linarith
  · have l := sq_lower h C ha sub reg 2 (by decide)
    norm_num [b] at t l
    rcases c with e|e <;> linarith

end LeapsInBounds.Proofs.BookRamsey518
