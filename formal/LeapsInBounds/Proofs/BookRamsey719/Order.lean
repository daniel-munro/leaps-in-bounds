module

public import LeapsInBounds.Proofs.BookRamsey719.Gram

@[expose] public section

/-!
# Choosing labels by degree and earlier columns
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V} {n : ℕ}

structure Ordered (A : Graph) (o : V) (n : ℕ) (f : ℕ → V) : Prop where
  degree : ∀ j k, j < k → k < n → count A o (f k) ≤ count A o (f j)
  initial : ∀ i j k, i < j → j < k → k < n →
    count A o (f j) = count A o (f k) →
    (∀ x < i, A (f x) (f j) = A (f x) (f k)) → A (f i) (f k) ≤ A (f i) (f j)

private abbrev Label (A : Graph) (o : V) (n : ℕ) := Fin n ≃ ↥(good A o)

private def degrees (e : Label A o n) : Lex (Fin n → ℤ) :=
  toLex fun i => count A o (e i)

private def rows (e : Label A o n) : Lex (Fin n → Lex (Fin n → ℤ)) :=
  toLex fun i => toLex fun j => A (e i) (e j)

private def key (e : Label A o n) := toLex (degrees e, rows e)

private theorem sorted (e : Label A o n) (top : ∀ b : Label A o n, key b ≤ key e)
    (j k : Fin n) (jk : j < k) : count A o (e k) ≤ count A o (e j) := by
  by_contra! w
  let e' := (Equiv.swap j k).trans e
  apply not_lt_of_ge (top e')
  apply Prod.Lex.left
  change Pi.Lex (· < ·) (· < ·) (fun i => count A o (e i)) (fun i => count A o (e' i))
  refine ⟨j, fun i hi => ?_,?_⟩
  · simp [e',Equiv.swap_apply_of_ne_of_ne hi.ne (lt_trans hi jk).ne]
  simpa [e'] using w

private theorem columns (e : Label A o n) (top : ∀ b : Label A o n, key b ≤ key e)
    (i j k : Fin n) (ij : i < j) (jk : j < k)
    (d : count A o (e j) = count A o (e k))
    (same : ∀ x < i, A (e x) (e j) = A (e x) (e k)) :
    A (e i) (e k) ≤ A (e i) (e j) := by
  by_contra! w
  let e' := (Equiv.swap j k).trans e
  have de : degrees e' = degrees e := by
    apply congrArg toLex
    funext x
    by_cases a : x = j
    · subst x; simpa [e'] using d.symm
    by_cases b : x = k
    · subst x; simpa [e'] using d
    simp only [e',Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a b]
  have early (x : Fin n) (hx : x ≤ i) : e' x = e x := by
    simp [e',Equiv.swap_apply_of_ne_of_ne (lt_of_le_of_lt hx ij).ne
      (lt_of_le_of_lt hx (lt_trans ij jk)).ne]
  apply not_lt_of_ge (top e')
  unfold key
  rw [de]
  apply Prod.Lex.right
  change Pi.Lex (· < ·) (· < ·) (fun x => toLex fun y => A (e x) (e y))
    (fun x => toLex fun y => A (e' x) (e' y))
  refine ⟨i, fun x hx => ?_,?_⟩
  · dsimp only
    rw [early x hx.le]
    apply congrArg toLex
    funext y
    by_cases a : y = j
    · subst y; simpa [e'] using same x hx
    by_cases b : y = k
    · subst y; simpa [e'] using (same x hx).symm
    simp [e',Equiv.swap_apply_of_ne_of_ne a b]
  dsimp only
  rw [early i le_rfl]
  change Pi.Lex (· < ·) (· < ·) (fun y => A (e i) (e y)) (fun y => A (e i) (e' y))
  refine ⟨j, fun y hy => ?_,?_⟩
  · simp [e',Equiv.swap_apply_of_ne_of_ne hy.ne (lt_trans hy jk).ne]
  simpa [e'] using w

theorem label_order (A : Graph) (o : V) (sz : (good A o).card = n) :
    ∃ f, Naming A o n f ∧ Ordered A o n f := by
  classical
  have inst : Nonempty (Label A o n) :=
    ⟨(Fintype.equivFinOfCardEq (by simpa using sz : Fintype.card ↥(good A o) = n)).symm⟩
  obtain ⟨e,_,hm⟩ := exists_max_image (univ : Finset (Label A o n)) key univ_nonempty
  have top (b) := hm b (mem_univ _)
  let f := fun i : ℕ => if h : i < n then (e ⟨i,h⟩).val else o
  have fval (i : Fin n) : f i.val = (e i).val := by simp [f,i.isLt]
  refine ⟨f,⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · intro i hi
    rw [fval ⟨i,hi⟩]
    exact (e _).property
  · intro i hi j hj eq
    rw [fval ⟨i,hi⟩, fval ⟨j,hj⟩] at eq
    exact congrArg Fin.val (e.injective (Subtype.ext eq))
  · intro x hx
    obtain ⟨i,w⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i.val,i.isLt,by rw [fval,w]⟩
  · intro j k jk kn
    have jn := lt_trans jk kn
    rw [fval ⟨j,jn⟩, fval ⟨k,kn⟩]
    exact sorted e top _ _ jk
  intro i j k ij jk kn d eq
  have jn := lt_trans jk kn
  have in' := lt_trans ij jn
  rw [fval ⟨j,jn⟩,fval ⟨k,kn⟩] at d eq ⊢
  rw [fval ⟨i,in'⟩]
  refine columns e top _ _ _ ij jk d (fun x hx => ?_)
  simpa only [fval] using eq x.val hx
end LeapsInBounds.Proofs.BookRamsey719
