module

public import LeapsInBounds.Proofs.BookRamsey614.Nineteen.Walks

@[expose] public section

/-!
# Weighted sum of five path inequalities
-/

namespace LeapsInBounds.Proofs.BookRamsey614.Nineteen

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {s : ℤ}
variable {A : Fin N → Fin N → ℤ}

def ph (A : Fin N → Fin N → ℤ) (o x : Fin N) :=
  let u := cdeg A (H A o) x + cdeg A (Q A o) x
  let v := cdeg A (G A o) x
  2*(u*u+(u+5)*v)
def pl (A : Fin N → Fin N → ℤ) (o x : Fin N) :=
  let p := cdeg A (H A o) x
  let v := cdeg A (G A o) x
  let q := cdeg A (Q A o) x
  2*(p*(p-1)-4*p+p*v+p*q)
def pm (A : Fin N → Fin N → ℤ) (o x : Fin N) :=
  let p := cdeg A (H A o) x
  p*(p-1)-8*p

def charge (A : Fin N → Fin N → ℤ) (o : Fin N) :=
  (∑ x ∈ H A o, ph A o x) + (∑ x ∈ L A o, pl A o x) + ∑ x ∈ M A o, pm A o x

def upper (i j q : ℤ) := i*(i-1)+i*j+2*i*q+3*j*q+4*q*(q-1)

variable (h : Avoiding 5 s A) {o : Fin N} (hk : top s A o)
include h hk

theorem path_bound :
    charge A o ≤ 2*upper (H A o).card (G A o).card (Q A o).card := by
  obtain ⟨hl,lm,fm,_⟩ := part A o
  have wHH := within h (H A o) (F A o) (M A o) 2 1 2 2 (by
    intro i hi j hj ne
    have pi := (mem_H.mp hi).2
    have pj := (mem_H.mp hj).2
    rw [one_mul]
    apply mixed h hk (near_H hi) (near_H hj) ne _ _ 3 _ fm (by omega)
    · intro x hx
      have := (ctrF hx).2
      omega
    intro x hx
    rcases mem_union.mp hx with u|u
    · exact ⟨(ctrF u).1, le_trans (ctrF u).2 (by decide)⟩
    · exact ⟨near_M u,(mem_M.mp u).2.2⟩)
  have wHG := across h (H A o) (G A o) (F A o) (F A o) 1 0 1 1 (by
    intro i hi j hj
    have pi := (mem_H.mp hi).2
    obtain ⟨p,l,r⟩ := fg hj
    have ne : i ≠ j := by rintro rfl; omega
    have t := plain h hk (near_H hi) p ne (F A o) 1 (fun _ hx => ctrF hx) (by omega)
    omega)
  have wHQ := across h (H A o) (Q A o) (H A o) (L A o) 2 1 1 2 (by
    intro i hi j hj
    have pi := (mem_H.mp hi).2
    have pj := (mem_Q.mp hj).2
    have ne : i ≠ j := by rintro rfl; omega
    have t := mixed h hk (near_H hi) (near_Q hj) ne _ _ 1 (fun _ hx => ctrF hx) hl
      (by omega) (fun x hx => by have := (mem_H.mp hx).2; omega)
    rcases h.binary i j with b|b <;> omega)
  have wGQ := across h (G A o) (Q A o) (H A o) (H A o) 1 0 0 3 (by
    intro i hi j hj
    obtain ⟨p,l,r⟩ := fg hi
    have pj := (mem_Q.mp hj).2
    have ne : i ≠ j := by rintro rfl; omega
    have t := plain h hk p (near_Q hj) ne (H A o) 0 (fun _ hx => ctrH hx) (by omega)
    rcases h.binary i j with b|b <;> omega)
  have wQQ := within h (Q A o) (H A o) (H A o) 1 0 0 4 (by
    intro i hi j hj ne
    have pi := (mem_Q.mp hi).2
    have pj := (mem_Q.mp hj).2
    have t := plain h hk (near_Q hi) (near_Q hj) ne (H A o) 0 (fun _ hx => ctrH hx) (by omega)
    rcases h.binary i j with b|b <;> omega)
  have br := bridge h (H A o) (G A o)
  rw [G,sum_union lm,show L A o ∪ M A o = G A o from rfl] at br
  rw [F,sum_union hl] at wHH wHG
  have swap (S T : Finset (Fin N)) : (∑ x ∈ H A o, cdeg A S x * cdeg A T x) =
      ∑ x ∈ H A o, cdeg A T x * cdeg A S x := sum_congr rfl fun _ _ => mul_comm _ _
  simp only [charge,ph,pl,pm,upper,mul_sub,mul_one,one_mul,zero_mul,add_mul,mul_add,
    sum_add_distrib,sum_sub_distrib,← mul_sum] at wHH wHG wHQ wGQ wQQ ⊢
  rw [swap (Q A o) (H A o),swap (Q A o) (G A o)]
  linarith only [wHH,wHG,wHQ,wGQ,wQQ,br]

end LeapsInBounds.Proofs.BookRamsey614.Nineteen
