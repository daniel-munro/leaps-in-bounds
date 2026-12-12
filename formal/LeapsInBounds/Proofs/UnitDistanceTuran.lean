module

public import LeapsInBounds.Proofs.UnitDistanceFour
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# A Turán bound for planar unit distances

A planar unit-distance graph has no four-clique. Turán's theorem therefore
bounds its number of edges by that of the balanced complete tripartite graph.
This gives the exact upper bounds for two and three points.
-/

namespace LeapsInBounds.Proofs.UnitDistanceTuran

open UnitDistance SimpleGraph

/-- At most ⌊n²/3⌋ pairs among n planar points are at unit distance. -/
public theorem upper (n : ℕ) : UpperBound n (n ^ 2 / 3) := by
  classical
  intro s hs
  let G := unitDistanceGraph (s : Set (EuclideanSpace ℝ (Fin 2)))
  have h : G.CliqueFree (3 + 1) := UnitDistanceFour.cliqueFree_four _
  change G.edgeSet.ncard ≤ _
  rw [Set.ncard_eq_toFinset_card']
  change G.edgeFinset.card ≤ _
  simpa [turanNumber_three, hs] using h.card_edgeFinset_le

public theorem upper_two : UpperBound 2 1 := upper 2

public theorem upper_three : UpperBound 3 3 := upper 3

end LeapsInBounds.Proofs.UnitDistanceTuran
