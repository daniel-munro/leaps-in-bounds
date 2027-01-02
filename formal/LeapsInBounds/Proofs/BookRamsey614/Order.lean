module

public import LeapsInBounds.Proofs.BookRamsey614.Positions

@[expose] public section

/-!
# Ordering the remaining vertices after fixing two or three positions
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o x y z : V} {c : ℕ}

def fixed (c : ℕ) := if c = 4 then 3 else 2
def presc (c i : ℕ) :=
  if c = 2 ∧ i = 0 then 3 else if 3 ≤ c ∧ i ≤ 1 then 4 else 5

abbrev Array2 := ℕ → ℕ → ℤ
def link (A : Graph) (f : ℕ → V) : Array2 := fun i j => A (f i) (f j)

structure Naming (A : Graph) (o : V) (c : ℕ) (f : ℕ → V) : Prop where
  into : ∀ i, i < 18 → f i ∈ N A o
  inj : ∀ i, i < 18 → ∀ j, j < 18 → f i = f j → i = j
  onto : ∀ x ∈ N A o, ∃ i, i < 18 ∧ f i = x
  order : ∀ i j k, i < j → j < k → k < 18 → fixed c ≤ j →
    (∀ a < i, A (f a) (f j) = A (f a) (f k)) → A (f i) (f k) ≤ A (f i) (f j)

private abbrev Label (A : Graph) (o : V) := Fin 18 ≃ ↥(N A o)
private def pins (c : ℕ) (x y z : V) (e : Label A o) :=
  (e 0).val = x ∧ (e 1).val = y ∧ (c = 4 → (e 2).val = z)
private def rows (e : Label A o) : Lex (Fin 18 → Lex (Fin 18 → ℤ)) :=
  toLex fun i => toLex fun j => A (e i) (e j)

private theorem pinning (h : Root A o) (a : x ∈ N A o) (b : y ∈ N A o) (ne : x ≠ y)
    (d : c = 4 → z ∈ N A o ∧ z ≠ x ∧ z ≠ y) :
    ∃ e : Label A o, pins c x y z e := by
  classical
  let f : Label A o := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,h.nsize] :
    Fintype.card ↥(N A o) = 18)).symm
  let i : Label A o := f.trans (Equiv.swap (f 0) ⟨x,a⟩)
  have ix : (i 0).val = x := by simp [i]
  let j : Label A o := i.trans (Equiv.swap (i 1) ⟨y,b⟩)
  have jy : (j 1).val = y := by simp [j]
  have jx : (j 0).val = x := by
    have g : i 0 ≠ i 1 := i.injective.ne (by decide)
    have l : i 0 ≠ ⟨y,b⟩ := fun e => ne (ix.symm.trans (congrArg Subtype.val e))
    simp [j,Equiv.swap_apply_of_ne_of_ne g l,ix]
  by_cases t : c = 4
  · obtain ⟨u,v,w⟩ := d t
    have g : j 0 ≠ j 2 := j.injective.ne (by decide)
    have l : j 0 ≠ ⟨z,u⟩ := fun e => v ((congrArg Subtype.val e).symm.trans jx)
    have p : j 1 ≠ j 2 := j.injective.ne (by decide)
    have q : j 1 ≠ ⟨z,u⟩ := fun e => w ((congrArg Subtype.val e).symm.trans jy)
    refine ⟨j.trans (Equiv.swap (j 2) ⟨z,u⟩),?_⟩
    simp [pins,Equiv.swap_apply_of_ne_of_ne g l,Equiv.swap_apply_of_ne_of_ne p q,jx,jy]
  exact ⟨j,jx,jy,fun e => (t e).elim⟩

private theorem columns (e : Label A o) (p : pins c x y z e)
    (top : ∀ b : Label A o, pins c x y z b → rows b ≤ rows e)
    (i j k : Fin 18) (ij : i < j) (jk : j < k) (free : fixed c ≤ j.val)
    (same : ∀ a < i, A (e a) (e j) = A (e a) (e k)) :
    A (e i) (e k) ≤ A (e i) (e j) := by
  by_contra! w
  let e' := (Equiv.swap j k).trans e
  have early (a : Fin 18) (ha : a < j) : e' a = e a := by
    simp [e',Equiv.swap_apply_of_ne_of_ne ha.ne (lt_trans ha jk).ne]
  have pp : pins c x y z e' := by
    unfold fixed at free
    have low : 2 ≤ j.val := by split_ifs at free <;> omega
    refine ⟨by rw [early 0 (by omega)];exact p.1,by rw [early 1 (by omega)];exact p.2.1,?_⟩
    intro t
    rw [ite_eq_left t] at free
    rw [early 2 (by omega)]
    exact p.2.2 t
  apply not_lt_of_ge (top e' pp)
  change Pi.Lex (· < ·) (· < ·) (fun a => toLex fun b => A (e a) (e b))
    (fun a => toLex fun b => A (e' a) (e' b))
  refine ⟨i, fun a ha => ?_,?_⟩
  · dsimp only
    rw [early a (lt_trans ha ij)]
    apply congrArg toLex
    funext b
    by_cases u : b = j
    · subst b; simpa [e'] using same a ha
    by_cases v : b = k
    · subst b; simpa [e'] using (same a ha).symm
    simp [e',Equiv.swap_apply_of_ne_of_ne u v]
  dsimp only
  rw [early i ij]
  change Pi.Lex (· < ·) (· < ·) (fun b => A (e i) (e b)) (fun b => A (e i) (e' b))
  refine ⟨j, fun b hb => ?_,?_⟩
  · simp only [early b hb]
  simpa [e'] using w

theorem Root.name (h : Root A o) (a : x ∈ N A o) (b : y ∈ N A o) (ne : x ≠ y)
    (d : c = 4 → z ∈ N A o ∧ z ≠ x ∧ z ≠ y) :
    ∃ f, Naming A o c f ∧ f 0 = x ∧ f 1 = y ∧ (c = 4 → f 2 = z) := by
  classical
  obtain ⟨f0,hf⟩ := pinning h a b ne d
  let S : Finset (Label A o) := univ.filter (pins c x y z)
  have se (g) : g ∈ S ↔ pins c x y z g := by simp [S]
  obtain ⟨e,he,m⟩ := exists_max_image S rows ⟨f0,(se _).mpr hf⟩
  have p := (se e).mp he
  have top (g) (t : pins c x y z g) := m g ((se _).mpr t)
  let f := fun i : ℕ => if k : i < 18 then (e ⟨i,k⟩).val else o
  have fval (i : Fin 18) : f i.val = (e i).val := by simp [f,i.isLt]
  refine ⟨f,⟨?_,?_,?_,?_⟩,p⟩
  · intro i hi
    rw [fval ⟨i,hi⟩]
    exact (e _).property
  · intro i hi j hj eq
    rw [fval ⟨i,hi⟩, fval ⟨j,hj⟩] at eq
    exact congrArg Fin.val (e.injective (Subtype.ext eq))
  · intro u hu
    obtain ⟨i,w⟩ := e.surjective ⟨u,hu⟩
    exact ⟨i.val,i.isLt,by rw [fval,w]⟩
  intro i j k ij jk kn t eq
  have jn := lt_trans jk kn
  have hi := lt_trans ij jn
  rw [fval ⟨j,jn⟩, fval ⟨k,kn⟩] at eq ⊢
  rw [fval ⟨i,hi⟩]
  refine columns e p top _ _ _ ij jk t (fun u hu => ?_)
  simpa only [fval] using eq u.val hu
end LeapsInBounds.Proofs.BookRamsey614
