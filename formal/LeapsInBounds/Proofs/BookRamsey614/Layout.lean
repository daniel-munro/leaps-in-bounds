module

public import LeapsInBounds.Proofs.BookRamsey614.Fields

@[expose] public section

/-!
# The ordered graph and its square conditions
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

def adj (B : Array2) (n i : ℕ) := (range n).filter fun j => B i j = 1

theorem mem_adj {B : Array2} {n i j : ℕ} : j ∈ adj B n i ↔ j < n ∧ B i j = 1 := by
  simp [adj]

def both (B : Array2) (i j : ℕ) :=
  (range 18).filter fun u => B i u = 1 ∧ B j u = 1

theorem mem_both {B : Array2} {i j u : ℕ} :
    u ∈ both B i j ↔ u < 18 ∧ B i u = 1 ∧ B j u = 1 := by simp [both]

def cell (v j i r : ℕ) : Finset ℕ := {v,j,i,r}

structure Box (B : Array2) (v j i r : ℕ) : Prop where
  one : v < 18
  two : j < 18
  apart : v ≠ j
  left : i ∈ both B v j
  right : r ∈ both B v j
  diff : i ≠ r

/-- Pairs with three common neighbours, if any, all contain the same position. -/
structure Layout (c : ℕ) (B : Array2) : Prop where
  type : c ≤ 4
  symm : ∀ i j, B i j = B j i
  diag : ∀ i, B i i = 0
  bit : ∀ i j, B i j = 0 ∨ B i j = 1
  degree : ∀ i < 18, (adj B 18 i).card = presc c i
  tri : ∀ i j k, i < 18 → j < 18 → k < 18 → B i j = 1 → B i k = 1 → B j k = 0
  distinct : c ≤ 1 → B 0 1 = 0
  small : c = 0 → (both B 0 1).card ≤ 1
  large : c = 1 → 3 ≤ (both B 0 1).card
  pair : ∀ i j, i < 18 → j < 18 → i ≠ j → i ≠ centre c → j ≠ centre c →
    (both B i j).card ≤ 2
  rule : ∀ v j i r, 2 ≤ c → v ≤ 1 → (c = 2 → v = 0) → Box B v j i r →
    c ≠ 2 ∧ 1-v ∉ cell v j i r ∧ (c = 4 → 2 ∈ cell v j i r)
  meet : c = 3 → ∀ v j i r u a b, v ≤ 1 → Box B v j i r → Box B (1-v) u a b →
    ¬ Disjoint (cell v j i r) (cell (1-v) u a b)
  order : ∀ i j k, i < j → j < k → k < 18 → fixed c ≤ j →
    (∀ a < i, B a j = B a k) → B i k ≤ B i j

theorem Layout.short {B : Array2} {c u v r s t : ℕ} (l : Layout c B)
    (a : u < 18) (b : v < 18) (ne : u ≠ v) (x : u ≠ centre c) (y : v ≠ centre c)
    (ar : r ∈ both B u v) (as' : s ∈ both B u v) (at' : t ∈ both B u v)
    (r1 : r ≠ s) (r2 : r ≠ t) : s = t := by
  by_contra k
  have q : ({r,s,t} : Finset ℕ) ⊆ both B u v := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨ar,as',at'⟩
  have z := (card_le_card q).trans (l.pair u v a b ne x y)
  simp [r1,r2,k] at z
end LeapsInBounds.Proofs.BookRamsey614
