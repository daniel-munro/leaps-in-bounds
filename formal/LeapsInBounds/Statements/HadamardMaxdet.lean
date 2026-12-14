module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hadamard's maximal determinant problem

Formal statements of bounds on `D(n)`: the largest absolute determinant of an
`n × n` matrix with entries `1` and `-1`.

A certificate for `hadamard-maxdet-{n}` with lower bound `d` must prove
`LowerBound n d`, and one with upper bound `d` must prove `UpperBound n d`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.HadamardMaxdet

/-- Every entry of `M` is `1` or `-1`. -/
def IsSignMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

/-- `D(n) ≥ d`: some `n × n` matrix with entries `±1` has absolute
determinant at least `d`. -/
def LowerBound (n d : ℕ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℤ, IsSignMatrix M ∧ (d : ℤ) ≤ |M.det|

/-- `D(n) ≤ d`: every `n × n` matrix with entries `±1` has absolute
determinant at most `d`. -/
def UpperBound (n d : ℕ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℤ, IsSignMatrix M → |M.det| ≤ d

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {n a b : ℕ} (hl : LowerBound n a)
    (hu : UpperBound n b) : a ≤ b := by
  obtain ⟨M, hM, ha⟩ := hl
  have := hu M hM
  exact_mod_cast ha.trans this

end LeapsInBounds.HadamardMaxdet
