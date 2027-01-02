module

public import LeapsInBounds.Proofs.BookRamsey614.CutTheory.Cut

@[expose] public section

/-!
# A four-cycle estimate for two adjacent even cases
-/

namespace LeapsInBounds.Proofs.BookRamsey614.Nineteen

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {s : ℤ}
variable {A : Fin N → Fin N → ℤ}

def top (s : ℤ) (A : Fin N → Fin N → ℤ) (o : Fin N) :=
  (N = 45 ∧ s = 15 ∧ deg A o = 20) ∨ (N = 41 ∧ s = 13 ∧ deg A o = 19)

def gap (A : Fin N → Fin N → ℤ) (o x : Fin N) := deg A o - deg A x

def cdeg (A : Fin N → Fin N → ℤ) (C : Finset (Fin N)) (x : Fin N) := ∑ y ∈ C, A x y
def tot (A : Fin N → Fin N → ℤ) (C : Finset (Fin N)) := ∑ x ∈ C, deg A x
def sqsum (A : Fin N → Fin N → ℤ) (C : Finset (Fin N)) := ∑ w, cdeg A C w ^ 2

def spill (A : Fin N → Fin N → ℤ) (o : Fin N) (C : Finset (Fin N)) (w : Fin N) :=
  if w ∉ C ∧ A o w = 1 then cdeg A C w * (cdeg A C w - 1) else 0

theorem spill_nonneg (o : Fin N) (C : Finset (Fin N)) (w : Fin N) : 0 ≤ spill A o C w := by
  unfold spill
  split
  · nlinarith [LeapsInBounds.Proofs.BookRamseyRow4.quad_ge (cdeg A C w) 0]
  · exact le_rfl

variable (h : Avoiding 5 s A)
include h
theorem flipdeg (C : Finset (Fin N)) (w : Fin N) : (∑ x ∈ C, A x w) = cdeg A C w :=
  sum_congr rfl fun x _ => h.symm x w

theorem sq_common (C : Finset (Fin N)) :
    (∑ x ∈ C, ∑ y ∈ C, common A x y) = sqsum A C := by
  unfold common
  simp_rw [show ∀ x, (∑ y ∈ C, ∑ z, A x z * A z y) = ∑ z, A x z * cdeg A C z by
    intro x; rw [sum_comm]; simp only [← mul_sum,cdeg]]
  rw [sum_comm]
  unfold sqsum
  exact sum_congr rfl fun w _ => by rw [← sum_mul,flipdeg h,sq]

theorem sq_upper (C : Finset (Fin N))
    (reg : ∀ x ∈ C, cdeg A C x = 2) :
    sqsum A C ≤ (2*(C.card:ℤ)-5)*tot A C + (3*((N:ℤ)-2-s)+10)*C.card - ((N:ℤ)-2-s)*(C.card:ℤ)^2 := by
  have pt (x y : Fin N) : common A x y ≤
      deg A x + deg A y - ((N:ℤ)-2-s) + ((N:ℤ)+3-s)*A x y - deg A x*A x y - A x y*deg A y +
        if x=y then ((N:ℤ)-2-s)-deg A x else 0 := by
    have b := deficit_nonnegative h x y
    unfold deficit at b
    split_ifs at * <;> nlinarith
  rw [← sq_common h]
  apply le_trans (sum_le_sum (s:=C) (fun x _ => sum_le_sum (s:=C) fun y _ => pt x y))
  have tt : (∑ x ∈ C, ∑ y ∈ C, A x y * deg A y) = 2 * tot A C := by
    rw [sum_comm,tot,mul_sum]
    exact sum_congr rfl fun y hy => by rw [← sum_mul,flipdeg h,reg _ hy]
  have row (x : Fin N) (hx : x ∈ C) :
      (∑ y ∈ C, (deg A x + deg A y - ((N:ℤ)-2-s) + ((N:ℤ)+3-s)*A x y - deg A x*A x y - A x y*deg A y +
         if x=y then ((N:ℤ)-2-s)-deg A x else 0)) =
      (C.card:ℤ)*deg A x + tot A C - (C.card:ℤ)*((N:ℤ)-2-s) + 2*((N:ℤ)+3-s) - deg A x*2 -
        (∑ y ∈ C, A x y * deg A y) + (((N:ℤ)-2-s)-deg A x) := by
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_ite_eq,
      ite_eq_left hx, show (∑ y ∈ C, A x y) = 2 from reg x hx, tot]
    ring
  rw [sum_congr rfl (fun x hx => row x hx)]
  rw [sum_add_distrib,sum_sub_distrib,tt]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul,tot]
  exact le_of_eq (by ring)

theorem sq_lower {o : Fin N} (C : Finset (Fin N))
    (sub : ∀ x ∈ C, A o x = 1) (reg : ∀ x ∈ C, cdeg A C x = 2) (t : ℤ) (tn : 0 ≤ t) :
    tot A C + (C.card:ℤ)*((C.card:ℤ)-1) + 2*C.card + 2*t*(tot A C - 6*C.card) -
      ((N:ℤ)-1-deg A o)*t*(t+1) + ∑ w, spill A o C w ≤ sqsum A C := by
  have root : cdeg A C o = C.card := by
    rw [cdeg,sum_congr rfl (fun x hx => sub x hx),sum_const,nsmul_eq_mul,mul_one]
  have extdeg : (∑ w, A o w * cdeg A C w) ≤ 5*(C.card:ℤ) := by
    simp only [cdeg,mul_sum]
    rw [sum_comm]
    change (∑ x ∈ C, common A o x) ≤ _
    have b := sum_le_sum (s:=C) fun x hx => h.red_cap _ _ (sub x hx)
    rw [sum_const,nsmul_eq_mul] at b
    linarith
  have all : (∑ w, cdeg A C w) = tot A C := by
    unfold cdeg
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun w _ => h.symm w x
  let tag (w : Fin N) : ℤ := if w = o then 1 else 0
  have st : (∑ w, tag w) = 1 := by simp [tag]
  have vt : (∑ w, tag w * cdeg A C w) = (C.card:ℤ) := by simp [tag,ite_mul,root]
  have pt (w : Fin N) :
      cdeg A C w + tag w * ((C.card:ℤ)*((C.card:ℤ)-1)) + 2 * ind C w +
        2*t*(cdeg A C w - A o w * cdeg A C w - tag w * cdeg A C w) -
        (1-A o w-tag w)*(t*(t+1)) + spill A o C w ≤ cdeg A C w ^ 2 := by
    by_cases e : w = o
    · subst w
      have no : o ∉ C := fun u => by have := sub o u; rw [h.loopless] at this; contradiction
      simp only [tag,ind,ite_eq_left rfl,ite_eq_right no,h.loopless,root,spill,zero_ne_one,and_false,ite_false]
      exact le_of_eq (by ring)
    simp only [tag,ite_eq_right e]
    by_cases r : w ∈ C
    · rw [reg _ r,sub _ r,show ind C w = 1 by simp [ind,r],show spill A o C w = 0 by simp [spill,r]]
      exact le_of_eq (by ring)
    rw [show ind C w = 0 by simp [ind,r]]
    rcases h.binary o w with b|b
    · rw [b,show spill A o C w = 0 by simp [spill,b]]; nlinarith [LeapsInBounds.Proofs.BookRamseyRow4.quad_ge (cdeg A C w) t]
    · rw [b,show spill A o C w = _ by exact ite_eq_left ⟨r,b⟩]; exact le_of_eq (by ring)
  have ss := sum_le_sum (s:=univ) fun w _ => pt w
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib] at ss
  have row : (∑ w, A o w) = deg A o := rfl
  rw [all,← sum_mul,st,← mul_sum,sum_ind,← mul_sum,sum_sub_distrib,sum_sub_distrib,all,vt,
    ← sum_mul,sum_sub_distrib,sum_sub_distrib,st,row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ss
  unfold sqsum
  linarith only [ss,mul_le_mul_of_nonneg_left extdeg tn]

end LeapsInBounds.Proofs.BookRamsey614.Nineteen
