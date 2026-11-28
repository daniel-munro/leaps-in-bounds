module

public import LeapsInBounds.Statements.Radical
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Moser's worm problem

Formal statements of bounds on the constant in Moser's worm problem: the
smallest area of a convex set in the plane that contains a congruent copy of
every curve of length 1.

A unit arc is a map `γ : ℝ → Plane`, continuous on `[0, 1]`, whose total
variation `eVariationOn γ [0, 1]` (its length) is 1. Its points are
`γ '' [0, 1]`. A worm cover is a convex set `U` such that every unit arc has an
image under some isometry of the plane (rotations, translations and
reflections) inside `U`. Covering every arc of length at most 1 instead would
change nothing, since a shorter arc extends to a unit arc by a segment at its
end, but arcs of length exactly 1 match Keller's formalization (2026).

Reflections are allowed, as in Keller (2026), who proves the current bounds,
and in Panraksa and Wichiramala (2019). Some covers (Wetzel 1973; Deng 2026)
were shown to cover with rotations and translations alone, which is a stronger
property, so their areas are also upper bounds here. Lower bounds proved with
reflections allowed also hold without them.

The area is the Lebesgue measure `volume U`. The bounds are stated for the
infimum, so that the statements don't depend on a smallest cover existing: a
lower bound says every worm cover has at least that area, and an upper bound
that some worm cover has at most that area. The variant without convexity,
which may have a smaller infimum, isn't covered here.

Bounds are stated for values that are sums of rational multiples of square
roots (see `LeapsInBounds.radical`), including rationals such as `0.239`. A
certificate for `moser-worm` with lower bound `radical terms d` must prove
`RadicalLowerBound terms d`, and one with that upper bound must prove
`RadicalUpperBound terms d`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.MoserWorm

open MeasureTheory

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `γ` is a unit arc: continuous on `[0, 1]`, with total variation 1 there. -/
def IsUnitArc (γ : ℝ → Plane) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ eVariationOn γ (Set.Icc 0 1) = 1

/-- `U` is a worm cover: it's convex, and every unit arc is congruent to a
subset of it. -/
def IsWormCover (U : Set Plane) : Prop :=
  Convex ℝ U ∧ ∀ γ : ℝ → Plane, IsUnitArc γ →
    ∃ f : Plane ≃ᵢ Plane, f '' (γ '' Set.Icc 0 1) ⊆ U

/-- The worm constant is at least `a`: every worm cover has area at least
`a`. -/
def LowerBound (a : ℝ) : Prop :=
  ∀ U, IsWormCover U → ENNReal.ofReal a ≤ volume U

/-- The worm constant is at most `a`: `a ≥ 0`, and some worm cover has area
at most `a`. -/
def UpperBound (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ U, IsWormCover U ∧ volume U ≤ ENNReal.ofReal a

/-- The worm constant is at least `radical terms d`. -/
def RadicalLowerBound (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound (radical terms d)

/-- The worm constant is at most `radical terms d`. -/
def RadicalUpperBound (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound (radical terms d)

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {a b : ℝ} (hl : LowerBound a)
    (hu : UpperBound b) : a ≤ b := by
  obtain ⟨hb, U, hU, hUb⟩ := hu
  exact (ENNReal.ofReal_le_ofReal_iff hb).1 ((hl U hU).trans hUb)

end LeapsInBounds.MoserWorm
