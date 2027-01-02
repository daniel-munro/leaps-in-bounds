module

public import LeapsInBounds.Proofs.BookRamsey518.Short

@[expose] public section

/-!
# Excluding induced four-cycles and certain five-cycles
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


variable (h : Avoiding 4 17 A)
include h

theorem no4 {o a b c d : V} (hk : 18 ≤ deg A o)
    (ha : A o a = 1) (hb : A o b = 1) (hc : A o c = 1) (hd : A o d = 1)
    (eab : A a b = 1) (ead : A a d = 1) (ebc : A b c = 1)
    (ecd : A c d = 1) (eac : A a c = 0) (ebd : A b d = 0)
    (nac : a ≠ c) (nbd : b ≠ d) : False := by
  have nab := red_ne h eab
  have nad := red_ne h ead
  have nbc := red_ne h ebc
  have ncd := red_ne h ecd
  apply no_short h (a:=a) hk {a,b,c,d}
  · simp
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with e|e|e|e <;> rw [e] <;> assumption
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with e|e|e|e <;> rw [e] <;>
      norm_num [cdeg,h.loopless,nab,nac,nad,nbc,nbd,ncd,
      eab,eac,ead,ebc,ebd,ecd,
      h.symm b a,h.symm c a,h.symm d a,h.symm c b,h.symm d b,h.symm d c]
  · left; simp [nab,nac,nad,nbc,nbd,ncd]

theorem no5 {o a b c d e : V} (hk : 18 ≤ deg A o) (hr : restricted A o a)
    (ha : A o a = 1) (hb : A o b = 1) (hc : A o c = 1) (hd : A o d = 1) (he : A o e = 1)
    (eab : A a b = 1) (eae : A a e = 1) (ebc : A b c = 1)
    (ecd : A c d = 1) (ede : A d e = 1) (eac : A a c = 0)
    (ead : A a d = 0) (ebd : A b d = 0) (ebe : A b e = 0)
    (ece : A c e = 0)
    (nac : a ≠ c) (nad : a ≠ d) (nbd : b ≠ d)
    (nbe : b ≠ e) (nce : c ≠ e) : False := by
  have nab := red_ne h eab
  have nae := red_ne h eae
  have nbc := red_ne h ebc
  have ncd := red_ne h ecd
  have nde := red_ne h ede
  apply no_short h (a:=a) hk {a,b,c,d,e}
  · simp
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with ex|ex|ex|ex|ex <;> rw [ex] <;> assumption
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with ex|ex|ex|ex|ex <;> rw [ex] <;>
      norm_num [cdeg,h.loopless,nab,nac,nad,nae,nbc,nbd,nbe,ncd,nce,nde,
      eab,eac,ead,eae,ebc,ebd,ebe,ecd,ece,ede,
      h.symm b a,h.symm c a,h.symm d a,h.symm e a,h.symm c b,h.symm d b,h.symm e b,h.symm d c,h.symm e c,h.symm e d]
  · right; refine ⟨?_,hr⟩; simp [nab,nac,nad,nae,nbc,nbd,nbe,ncd,nce,nde]


end LeapsInBounds.Proofs.BookRamsey518
