module

public import Mathlib.InformationTheory.Hamming

/-!
# Ternary covering codes

Formal statements of bounds on `K₃(n, R)`: the fewest words of length `n`
over the alphabet `{0, 1, 2}` such that every word of length `n` is within
Hamming distance `R` of one of them, differing from it in at most `R`
coordinates.

A certificate for `ternary-covering-code-{n}-{R}` with lower bound `k` must
prove `LowerBound n R k`, and one with upper bound `k` must prove
`UpperBound n R k`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.TernaryCoveringCode

/-- `C` is a ternary code of length `n` with covering radius at most `R`:
every word is within Hamming distance `R` of some word of `C`. -/
def IsCovering {n : ℕ} (R : ℕ) (C : Finset (Fin n → Fin 3)) : Prop :=
  ∀ x : Fin n → Fin 3, ∃ c ∈ C, hammingDist x c ≤ R

/-- `K₃(n, R) ≥ k`: every ternary code of length `n` and covering radius at
most `R` has at least `k` words. -/
def LowerBound (n R k : ℕ) : Prop :=
  ∀ C : Finset (Fin n → Fin 3), IsCovering R C → k ≤ C.card

/-- `K₃(n, R) ≤ k`: some ternary code of length `n` and covering radius at
most `R` has at most `k` words. -/
def UpperBound (n R k : ℕ) : Prop :=
  ∃ C : Finset (Fin n → Fin 3), IsCovering R C ∧ C.card ≤ k

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {n R k l : ℕ} (hl : LowerBound n R k)
    (hu : UpperBound n R l) : k ≤ l := by
  obtain ⟨C, hC, hl'⟩ := hu
  exact (hl C hC).trans hl'

end LeapsInBounds.TernaryCoveringCode
