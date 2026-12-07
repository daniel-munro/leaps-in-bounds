module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The Erdős unit distance problem

Formal statements of bounds on `u(n)`: the largest number of pairs of points
at distance exactly 1 among `n` points in the plane.

The pairs at distance 1 among the points of a set `s` are the edges of its
unit distance graph, whose vertices are the points of `s`.

A certificate for `unit-distance-{n}` with lower bound `k` must prove
`LowerBound n k`, and one with upper bound `k` must prove `UpperBound n k`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.UnitDistance

/-- The unit distance graph of a set of points in the plane: two points are
adjacent when they're at distance exactly 1. -/
def unitDistanceGraph (s : Set (EuclideanSpace ℝ (Fin 2))) : SimpleGraph s where
  Adj x y := dist (x : EuclideanSpace ℝ (Fin 2)) y = 1
  symm := ⟨fun x y h => by rwa [dist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The number of pairs of points of `s` at distance exactly 1. -/
noncomputable def unitPairs (s : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (unitDistanceGraph (s : Set (EuclideanSpace ℝ (Fin 2)))).edgeSet.ncard

/-- `u(n) ≥ k`: some `n` points in the plane have at least `k` pairs at
distance 1. -/
def LowerBound (n k : ℕ) : Prop :=
  ∃ s : Finset (EuclideanSpace ℝ (Fin 2)), s.card = n ∧ k ≤ unitPairs s

/-- `u(n) ≤ k`: every `n` points in the plane have at most `k` pairs at
distance 1. -/
def UpperBound (n k : ℕ) : Prop :=
  ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), s.card = n → unitPairs s ≤ k

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {n k l : ℕ} (hl : LowerBound n k)
    (hu : UpperBound n l) : k ≤ l := by
  obtain ⟨s, hs, hk⟩ := hl
  exact hk.trans (hu s hs)

end LeapsInBounds.UnitDistance
