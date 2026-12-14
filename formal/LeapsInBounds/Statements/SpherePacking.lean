module

public import LeapsInBounds.Statements.Radical
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Sphere packing densities

Formal statements of bounds on the sphere packing density `Δₙ` of `ℝⁿ`: the
supremum, over packings of congruent balls with pairwise disjoint interiors, of
the fraction of space the balls cover.

Density doesn't depend on the radius, so packings are of unit balls, with
centers at distance at least `2` from each other. A packing's density is its
upper density: the `limsup`, as `R → ∞`, of the fraction of the ball of radius
`R` about the origin that the balls cover. It's computed in `ℝ≥0∞`, where the
`limsup` always exists.

Bounds are stated for values that are sums of rational multiples of square
roots (see `LeapsInBounds.radical`), including rationals such as `0.2536`. A
certificate for `sphere-packing-{n}` with lower bound `radical terms d` must
prove `RadicalLowerBound n terms d`, and one with that upper bound must prove
`RadicalUpperBound n terms d`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.SpherePacking

open MeasureTheory Filter
open scoped ENNReal

/-- Euclidean space `ℝⁿ`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The centers `X` of a packing of unit balls: any two are at distance at
least `2`, so the open unit balls about them are disjoint. -/
def IsPacking {n : ℕ} (X : Set (Space n)) : Prop :=
  X.Pairwise fun x y => 2 ≤ dist x y

/-- The fraction of the ball of radius `R` about the origin covered by the unit
balls centered at the points of `X`. -/
noncomputable def finiteDensity {n : ℕ} (X : Set (Space n)) (R : ℝ) : ℝ≥0∞ :=
  volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : Space n) R) /
    volume (Metric.ball (0 : Space n) R)

/-- The (upper) density of the packing of unit balls centered at `X`. -/
noncomputable def density {n : ℕ} (X : Set (Space n)) : ℝ≥0∞ :=
  limsup (finiteDensity X) atTop

/-- `Δₙ ≥ a`: some packing of unit balls in `ℝⁿ` has density at least `a`. -/
def LowerBound (n : ℕ) (a : ℝ) : Prop :=
  ∃ X : Set (Space n), IsPacking X ∧ ENNReal.ofReal a ≤ density X

/-- `Δₙ ≤ a`: every packing of unit balls in `ℝⁿ` has density at most `a`. -/
def UpperBound (n : ℕ) (a : ℝ) : Prop :=
  ∀ X : Set (Space n), IsPacking X → density X ≤ ENNReal.ofReal a

/-- `Δₙ ≥ radical terms d`. -/
def RadicalLowerBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound n (radical terms d)

/-- `Δₙ ≤ radical terms d`. -/
def RadicalUpperBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound n (radical terms d)

/-- Sanity check on the definitions: a lower bound never exceeds a nonnegative
upper bound. -/
theorem LowerBound.le_of_upperBound {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) (hl : LowerBound n a)
    (hu : UpperBound n b) : a ≤ b := by
  obtain ⟨X, hX, ha⟩ := hl
  exact (ENNReal.ofReal_le_ofReal_iff hb).1 (ha.trans (hu X hX))

end LeapsInBounds.SpherePacking
