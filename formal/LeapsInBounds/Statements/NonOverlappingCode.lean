module

public import Mathlib.Data.Finset.Card

/-!
# Binary non-overlapping codes

Formal statements of bounds on `S(n)`: the largest number of binary words of
length `n` such that no nonempty proper prefix of a word is a suffix of a word,
the same word or another. Such codes are also called cross-bifix-free.

A certificate for `binary-nonoverlapping-code-{n}` with lower bound `k` must
prove `LowerBound n k`, and one with upper bound `k` must prove
`UpperBound n k`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.NonOverlappingCode

/-- The prefix of `u` of some length `l` with `0 < l < n` is the suffix of
`v` of length `l`. -/
def Overlaps {n : ℕ} (u v : Fin n → Fin 2) : Prop :=
  ∃ l, 0 < l ∧ ∃ hl : l < n, ∀ i (hi : i < l), u ⟨i, by omega⟩ = v ⟨n - l + i, by omega⟩

/-- `C` is a non-overlapping code: no word's nonempty proper prefix is a
suffix of a word of `C`, including itself. -/
def IsNonOverlapping {n : ℕ} (C : Finset (Fin n → Fin 2)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ¬ Overlaps u v

/-- `S(n) ≥ k`: some binary non-overlapping code of length `n` has at least
`k` words. -/
def LowerBound (n k : ℕ) : Prop :=
  ∃ C : Finset (Fin n → Fin 2), IsNonOverlapping C ∧ k ≤ C.card

/-- `S(n) ≤ k`: every binary non-overlapping code of length `n` has at most
`k` words. -/
def UpperBound (n k : ℕ) : Prop :=
  ∀ C : Finset (Fin n → Fin 2), IsNonOverlapping C → C.card ≤ k

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {n k l : ℕ} (hl : LowerBound n k)
    (hu : UpperBound n l) : k ≤ l := by
  obtain ⟨C, hC, hk⟩ := hl
  exact hk.trans (hu C hC)

end LeapsInBounds.NonOverlappingCode
