module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

/-!
# Narrow admissible tuples

Formal statements of bounds on `H(k)`: the smallest diameter of an admissible
`k`-tuple. A set of integers is admissible if, for every prime `p`, it misses
at least one residue class modulo `p`. The diameter of a set is the
difference between its largest and smallest elements, and since admissibility
is unchanged by translation, elements are taken to be natural numbers.

A certificate for `admissible-tuple-{k}` with lower bound `L` must prove
`LowerBound k L`, and one with upper bound `L` must prove `UpperBound k L`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.AdmissibleTuple

/-- The set `s` is admissible: for every prime `p`, some residue class
modulo `p` contains no element of `s`. -/
def IsAdmissible (s : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ a ∈ s, (a : ZMod p) ≠ r

/-- `H(k) ≥ L`: every admissible set of `k` natural numbers has two elements
at least `L` apart. -/
def LowerBound (k L : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = k → IsAdmissible s → ∃ a ∈ s, ∃ b ∈ s, L ≤ b - a

/-- `H(k) ≤ L`: some admissible set of `k` natural numbers lies in
`0, …, L`. -/
def UpperBound (k L : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card = k ∧ IsAdmissible s ∧ ∀ a ∈ s, a ≤ L

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {k m L : ℕ} (hl : LowerBound k m)
    (hu : UpperBound k L) : m ≤ L := by
  obtain ⟨s, hcard, hs, hle⟩ := hu
  obtain ⟨a, -, b, hb, h⟩ := hl s hcard hs
  have := hle b hb
  omega

end LeapsInBounds.AdmissibleTuple
