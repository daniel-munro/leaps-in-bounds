module

public import LeapsInBounds.Statements.Radical
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Covering a sphere with equal caps

Formal statements of bounds on `r(n)`: the smallest angular radius, in degrees,
such that `n` closed spherical caps of that radius cover the unit sphere in
`ℝ³`. A cap of angular radius `a` degrees around a unit vector `x` is the set
of unit vectors `y` with `InnerProductGeometry.angle x y ≤ a * π / 180`, the
angle being in radians.

Bounds are stated for values that are sums of rational multiples of square
roots (see `LeapsInBounds.radical`), including rationals such as `37.3774`. A
certificate for `spherical-covering-{n}` with lower bound `radical terms d` must
prove `RadicalLowerBound n terms d`, and one with that upper bound must prove
`RadicalUpperBound n terms d`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.SphericalCovering

open Real

/-- Euclidean space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The caps of angular radius `a` degrees around the `n` points `x i` on the
unit sphere cover it: every point of the unit sphere is within `a` degrees of
one of them. -/
def Covers {n : ℕ} (a : ℝ) (x : Fin n → Space) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧
    ∀ y : Space, ‖y‖ = 1 → ∃ i, InnerProductGeometry.angle (x i) y ≤ a * π / 180

/-- `r(n) ≥ a`: no `n` caps of angular radius less than `a` degrees cover the
unit sphere. -/
def LowerBound (n : ℕ) (a : ℝ) : Prop :=
  ∀ b, ∀ x : Fin n → Space, Covers b x → a ≤ b

/-- `r(n) ≤ a`: some `n` caps of angular radius `a` degrees cover the unit
sphere. -/
def UpperBound (n : ℕ) (a : ℝ) : Prop :=
  ∃ x : Fin n → Space, Covers a x

/-- `r(n) ≥ radical terms d`. -/
def RadicalLowerBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound n (radical terms d)

/-- `r(n) ≤ radical terms d`. -/
def RadicalUpperBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound n (radical terms d)

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {n : ℕ} {a b : ℝ} (hl : LowerBound n a)
    (hu : UpperBound n b) : a ≤ b := by
  obtain ⟨x, hx⟩ := hu
  exact hl b x hx

end LeapsInBounds.SphericalCovering
