module

public import Mathlib.InformationTheory.Hamming

/-!
# Binary codes

Formal statements of bounds on `A(n, d)`: the largest number of binary words
of length `n`, any two of them at Hamming distance at least `d`, the number of
coordinates in which they differ.

A certificate for `binary-code-{n}-{d}` with lower bound `k` must prove
`LowerBound n d k`, and one with upper bound `k` must prove
`UpperBound n d k`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.BinaryCode

/-- `C` is a binary code of length `n` with minimum distance at least `d`:
any two distinct words of `C` differ in at least `d` coordinates. -/
def IsCode {n : ℕ} (d : ℕ) (C : Finset (Fin n → Fin 2)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- `A(n, d) ≥ k`: some binary code of length `n` and minimum distance at
least `d` has at least `k` words. -/
def LowerBound (n d k : ℕ) : Prop :=
  ∃ C : Finset (Fin n → Fin 2), IsCode d C ∧ k ≤ C.card

/-- `A(n, d) ≤ k`: every binary code of length `n` and minimum distance at
least `d` has at most `k` words. -/
def UpperBound (n d k : ℕ) : Prop :=
  ∀ C : Finset (Fin n → Fin 2), IsCode d C → C.card ≤ k

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {n d k l : ℕ} (hl : LowerBound n d k)
    (hu : UpperBound n d l) : k ≤ l := by
  obtain ⟨C, hC, hk⟩ := hl
  exact hk.trans (hu C hC)

end LeapsInBounds.BinaryCode
