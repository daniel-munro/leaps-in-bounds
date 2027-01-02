module

public import LeapsInBounds.Proofs.BookRamsey614.Corners

@[expose] public section

/-!
# Every required edge passes the tests
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {B : Array2} {c g i j v b r z m : ℕ}

variable (l : Layout c B) (p : Partial B 18 i j g)
include l p

theorem tied (ij : i+1 < j) (jn : j < 18) (ne : fixed c < j) (e : B i j = 1) :
    rowBits g (j-1) ≠ rowBits g j := by
  intro q
  have bj : j < 18 := by omega
  have val (x : ℕ) (a : x < i) (k : ℕ) (_q : i < k) (d : k < 18) :
      (rowBits g k).testBit x = true ↔ B x k = 1 := by
    rw [row_bit,p k (by omega) x (by omega),l.symm k x]
    unfold Seen
    simp [a,d,show x < 18 by omega]
  have eq (x) (a : x < i) : B x (j-1) = B x j := by
    have u := val x a (j-1) (by omega) (by omega)
    rw [q,val x a j (by omega) jn] at u
    have s := l.bit x (j-1)
    have t := l.bit x j
    omega
  have z := l.order i (j-1) j (by omega) (by omega) jn (by omega) eq
  have f := l.bit i (j-1)
  have a : (rowBits g (j-1)).testBit i = true := by
    rw [row_bit,p (j-1) (by omega) i (by omega),l.symm (j-1) i]
    unfold Seen
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  rw [q,p.missing (by omega) bj] at a
  contradiction

theorem allowed_of (ij : i < j) (jn : j < 18) (e : B i j = 1) :
    allowed c i j g = true := by
  have a := p.entry l ij jn e
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨?_,a.disjoint⟩,a.room⟩,?_⟩,a.sideOK⟩,a.swap.sideOK⟩,?_⟩
  · by_cases u : j = i+1 ∨ j ≤ fixed c
    · exact Or.inl u
    exact Or.inr (tied l p (by omega) jn (by omega) e)
  · by_contra! t
    obtain ⟨⟨u,rfl⟩,rfl⟩ := t
    have := l.distinct (by omega)
    omega
  by_cases t : c ≤ 1
  · exact Or.inl t
  have r : 2 ≤ c := by omega
  right
  refine ⟨⟨a.cornerOK r (by decide) (fun _ => rfl),
    a.swap.cornerOK r (by decide) (fun _ => rfl)⟩,?_⟩
  by_cases u : c = 2
  · exact Or.inl u
  exact Or.inr ⟨a.cornerOK r le_rfl (fun q => (u q).elim),
    a.swap.cornerOK r le_rfl (fun q => (u q).elim)⟩
end LeapsInBounds.Proofs.BookRamsey614
