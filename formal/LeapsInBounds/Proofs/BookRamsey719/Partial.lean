module

public import LeapsInBounds.Proofs.BookRamsey719.Layout

@[expose] public section

/-!
# Partial adjacency matrices in row order
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {n m i j g : ℕ} {B : Array2}

def Seen (i j x y : ℕ) :=
  x < i ∨ y < i ∨ (x = i ∧ y < j) ∨ (y = i ∧ x < j)

def Partial (B : Array2) (n i j g : ℕ) :=
  ∀ x < 17, ∀ y < 17, g.testBit (18*x+y) = true ↔
    x < n ∧ y < n ∧ B x y = 1 ∧ Seen i j x y

theorem first (B : Array2) (n : ℕ) (diag : ∀ i, B i i = 0) : Partial B n 0 1 0 := by
  intro x _ y _
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff,Seen]
  rintro ⟨_,_,b,c⟩
  have e : x = y := by omega
  rw [e,diag] at b; contradiction

theorem Partial.read (p : Partial B n i j g) (x : ℕ) (hx : x < 17) (y : ℕ)
    (hy : (rowBits g x).testBit y = true) : y ∈ adj B n x ∧ Seen i j x y := by
  obtain ⟨a,w⟩ := (row_bit _ _ _).mp hy
  obtain ⟨_,u,v,s⟩ := (p x hx y a).mp w
  exact ⟨mem_adj.mpr ⟨u,v⟩,s⟩

theorem Partial.missing (p : Partial B n i j g) (ij : i < j) (bj : j < 17) :
    (rowBits g j).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have v := (p.read j bj i h).2
  unfold Seen at v
  omega

variable (l : Layout n m B) (p : Partial B n i j g)
include l p

theorem skip (e : B i j ≠ 1) : Partial B n i (j+1) g := by
  intro x a y b
  rw [p x a y b]
  have u : B x y = 1 → ¬(x = i ∧ y = j) ∧ ¬(x = j ∧ y = i) := by
    intro xy
    constructor
    · rintro ⟨rfl,rfl⟩; contradiction
    rintro ⟨rfl,rfl⟩
    exact e ((l.symm _ _).trans xy)
  unfold Seen
  grind

theorem join (ij : i < j) (jn : j < n) (e : B i j = 1) :
    Partial B n i (j+1) (joinBits g i j) := by
  intro x a y b
  have inv : B j i = 1 := (l.symm _ _).trans e
  have bn := l.bound
  have d1 : 18*i+j = 18*x+y ↔ x = i ∧ y = j := by omega
  have d2 : 18*j+i = 18*x+y ↔ x = j ∧ y = i := by omega
  simp only [joinBits,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow,decide_eq_true_eq,d1,d2,p x a y b,Seen]
  grind

theorem next (done : ∀ k, k ∈ adj B n i → k < j) :
    Partial B n (i+1) (i+2) g := by
  intro x a y b
  rw [p x a y b]
  have u (w : B x y = 1) (xn : x < n) (yn : y < n) :
      x ≠ y ∧ (x = i → y < j) ∧ (y = i → x < j) := by
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      rw [l.diag] at w; contradiction
    · rintro rfl; exact done _ (mem_adj.mpr ⟨yn,w⟩)
    rintro rfl; exact done _ (mem_adj.mpr ⟨xn,(l.symm _ _).trans w⟩)
  unfold Seen
  grind
end LeapsInBounds.Proofs.BookRamsey719
