module

public import LeapsInBounds.Proofs.BookRamsey614.Nineteen.Cycle

@[expose] public section

/-!
# Bounding two-step paths with one prescribed middle vertex
-/

namespace LeapsInBounds.Proofs.BookRamsey614.Nineteen

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {s : ℤ}
variable {A : Fin N → Fin N → ℤ}

def J (A : Fin N → Fin N → ℤ) (S : Finset (Fin N)) (x y : Fin N) :=
  S.filter fun z => A x z = 1 ∧ A y z = 1
def ct (A : Fin N → Fin N → ℤ) (S : Finset (Fin N)) (x y : Fin N) := ((J A S x y).card : ℤ)

@[simp] theorem mem_J {S : Finset (Fin N)} {x y z : Fin N} :
    z ∈ J A S x y ↔ z ∈ S ∧ A x z = 1 ∧ A y z = 1 := by simp [J]

def near (A : Fin N → Fin N → ℤ) (o x : Fin N) := A o x = 1 ∧ 0 ≤ gap A o x

theorem pair_lower {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i, 0 ≤ f i) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    f i + f j ≤ ∑ u ∈ s, f u := by
  have sub : ({i,j} : Finset ι) ⊆ s := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [hne] using sum_le_sum_of_subset_of_nonneg sub
    (f := f) (fun z _ _ => hf z)

variable (h : Avoiding 5 s A) {o : Fin N} (hk : top s A o)
include h hk

theorem chord {a b c : Fin N} (ha : near A o a) (hb : near A o b) (hc : near A o c)
    (ab : A a b = 1) (ac : A a c = 1)
    (small : gap A o a + gap A o b + gap A o c ≤ 8) : A b c = 0 := by
  rcases h.binary b c with z|z
  · exact z
  have t := BookRamsey614.CutTheory.k4_sum h ha.1 hb.1 hc.1 ab ac z
  unfold gap at small
  rcases hk with ⟨hn,_,hd⟩|⟨hn,_,hd⟩ <;> omega

theorem square {a b c d : Fin N}
    (ha : near A o a) (hb : near A o b) (hc : near A o c) (hd : near A o d)
    (ab : A a b = 1) (ad : A a d = 1) (cb : A c b = 1) (cd : A c d = 1)
    (small : gap A o a + gap A o b + gap A o c + gap A o d ≤ 8)
    (nac : a ≠ c) (nbd : b ≠ d) :
    2*(deg A a + deg A b + deg A c + deg A d) +
      (∑ w, spill A o {a,b,c,d} w) ≤ 8*deg A o - 12 := by
  have bc : A b c = 1 := (h.symm _ _).trans cb
  have ac := chord h hk hb ha hc ((h.symm _ _).trans ab) bc (by linarith [hd.2])
  have bd := chord h hk ha hb hd ab ad (by linarith [hc.2])
  have nab := red_ne h ab
  have nad := red_ne h ad
  have nbc := red_ne h bc
  have ncd := red_ne h cd
  let C : Finset (Fin N) := {a,b,c,d}
  have sub : ∀ x ∈ C, A o x = 1 := by
    intro x hx
    simp only [C,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ha.1
    · exact hb.1
    · exact hc.1
    · exact hd.1
  have reg : ∀ x ∈ C, cdeg A C x = 2 := by
    intro x hx
    simp only [C,mem_insert,mem_singleton] at hx
    rcases hx with e|e|e|e <;> rw [e] <;>
      norm_num [C,cdeg,h.loopless,nab,nac,nad,nbc,nbd,ncd,
      ab,ac,ad,bc,bd,cd,h.symm b a,h.symm c a,h.symm d a,
      h.symm c b,h.symm d b,h.symm d c]
  have t := sq_upper h C reg
  have u := sq_lower h C sub reg 2 (by decide)
  have card : C.card = 4 := by simp [C,nab,nac,nad,nbc,nbd,ncd]
  have st : tot A C = deg A a + deg A b + deg A c + deg A d := by
    simp [tot,C,nab,nac,nad,nbc,nbd,ncd]; ring
  change 2*(deg A a + deg A b + deg A c + deg A d) + (∑ w, spill A o C w) ≤ 8*deg A o - 12
  rcases hk with ⟨hn,hs,hd⟩|⟨hn,hs,hd⟩ <;>
    norm_num [card,st,show (N:ℤ) = _ from congrArg Nat.cast hn,hs,hd] at t u ⊢ <;> linarith

theorem two_tips {a c : Fin N} (ha : near A o a) (hc : near A o c) (ne : a ≠ c)
    {S : Finset (Fin N)} {p : ℤ} (hs : ∀ x ∈ S, near A o x ∧ gap A o x ≤ p)
    (small : gap A o a + gap A o c + 2*p ≤ 8)
    {b d : Fin N} (hb : b ∈ J A S a c) (hd : d ∈ J A S a c) (nbd : b ≠ d) :
    ct A S a c ≤ gap A o a + gap A o c + gap A o b + p - 4 := by
  obtain ⟨sb,ab,cb⟩ := mem_J.mp hb
  obtain ⟨sd,ad,cd⟩ := mem_J.mp hd
  have t := square h hk ha (hs _ sb).1 hc (hs _ sd).1 ab ad cb cd
    (by linarith [(hs _ sb).2,(hs _ sd).2]) ne nbd
  let C : Finset (Fin N) := {a,b,c,d}
  have pt (x : Fin N) (hx : x ∈ J A S a c) :
      2 ≤ spill A o C x + (if b=x then 2 else 0) + (if d=x then 2 else 0) := by
    have z := spill_nonneg (A:=A) o C x
    by_cases bx : b = x
    · split_ifs <;> omega
    by_cases dx : d = x
    · split_ifs; omega
    obtain ⟨sx,ax,cx⟩ := mem_J.mp hx
    have out : x ∉ C := by simp [C,(red_ne h ax).symm,(red_ne h cx).symm,Ne.symm bx,Ne.symm dx]
    have two := pair_lower C (A x) (BookRamseyRow4.A_nonneg h x) (show a ∈ C by simp [C])
      (show c ∈ C by simp [C]) ne
    rw [h.symm x a,h.symm x c,ax,cx] at two
    change 1+1 ≤ cdeg A C x at two
    rw [ite_eq_right bx,ite_eq_right dx,spill,ite_eq_left ⟨out,(hs _ sx).1.1⟩]
    nlinarith
  have q := sum_le_sum (s:=J A S a c) pt
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq,
    ite_eq_left hb,ite_eq_left hd] at q
  have extl : (∑ x ∈ J A S a c, spill A o C x) ≤ ∑ x, spill A o C x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => spill_nonneg _ _ _
  change 2*(deg A a + deg A b + deg A c + deg A d) + (∑ w, spill A o C w) ≤ 8*deg A o - 12 at t
  have z := (hs _ sd).2
  unfold gap at z ⊢
  unfold ct
  linarith

theorem fixed {a c : Fin N} (ha : near A o a) (hc : near A o c) (ne : a ≠ c)
    {S : Finset (Fin N)} {p : ℤ} (hs : ∀ x ∈ S, near A o x ∧ gap A o x ≤ p)
    (small : gap A o a + gap A o c + 2*p ≤ 8) {b : Fin N} (hb : b ∈ J A S a c) :
    A a c = 0 ∧ ct A S a c ≤ max 1 (gap A o a + gap A o c + gap A o b + p - 4) := by
  obtain ⟨sb,ab,cb⟩ := mem_J.mp hb
  constructor
  · exact chord h hk (hs _ sb).1 ha hc ((h.symm _ _).trans ab) ((h.symm _ _).trans cb)
      (by linarith [(hs _ sb).2,(hs _ sb).1.2])
  by_cases u : 1 < (J A S a c).card
  · obtain ⟨d,hd,e,he,t⟩ := one_lt_card.mp u
    apply le_max_of_le_right
    by_cases v : b = d
    · exact two_tips h hk ha hc ne hs small hb he (by subst d; exact t)
    exact two_tips h hk ha hc ne hs small hb hd v
  exact le_max_of_le_left (by unfold ct; omega)

end LeapsInBounds.Proofs.BookRamsey614.Nineteen
