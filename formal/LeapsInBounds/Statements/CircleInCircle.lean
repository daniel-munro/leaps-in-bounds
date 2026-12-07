module

public import LeapsInBounds.Statements.Radical
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Packing unit circles in a circle

Formal statements of bounds on `R(n)`: the radius of the smallest circle into
which `n` unit circles can be packed.

A packing places `n` closed unit disks inside the closed disk of radius `R`
with pairwise disjoint interiors. Every disk of radius `R` is congruent to the
one centered at the origin, so that one is used.

Bounds are stated for values that are sums of rational multiples of square
roots (see `LeapsInBounds.radical`), including rationals. A certificate for
`circle-in-circle-{n}` with lower bound `radical terms d` must prove
`RadicalLowerBound n terms d`, and one with that upper bound must prove
`RadicalUpperBound n terms d`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.CircleInCircle

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `c` places `n` closed unit disks with centers `c i` in the closed disk of
radius `R` centered at the origin, with pairwise disjoint interiors. -/
def IsPacking {n : ℕ} (R : ℝ) (c : Fin n → Plane) : Prop :=
  0 ≤ R ∧ (∀ i, Metric.closedBall (c i) 1 ⊆ Metric.closedBall (0 : Plane) R) ∧
    ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)

/-- `R(n) ≥ a`: no packing of `n` unit circles fits in a circle of radius less
than `a`. -/
def LowerBound (n : ℕ) (a : ℝ) : Prop :=
  ∀ R, ∀ c : Fin n → Plane, IsPacking R c → a ≤ R

/-- `R(n) ≤ a`: `n` unit circles can be packed in a circle of radius `a`. -/
def UpperBound (n : ℕ) (a : ℝ) : Prop :=
  ∃ c : Fin n → Plane, IsPacking a c

/-- `R(n) ≥ radical terms d`. -/
def RadicalLowerBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound n (radical terms d)

/-- `R(n) ≤ radical terms d`. -/
def RadicalUpperBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound n (radical terms d)

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {n : ℕ} {a b : ℝ} (hl : LowerBound n a)
    (hu : UpperBound n b) : a ≤ b := by
  obtain ⟨c, hc⟩ := hu
  exact hl b c hc

end LeapsInBounds.CircleInCircle
