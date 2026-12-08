module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.SnakeCubeSearch
import Mathlib.Data.Fintype.Pi

/-! Upper bound for induced paths in the 2-cube. Translating and cyclically
permuting coordinates fixes the first edge at 0-1. -/

namespace LeapsInBounds.Proofs.SnakeTwoUpper

open SnakeInTheBox SnakeCubeSearch

private abbrev Vertex := Fin 2 → Bool

private theorem faithful : ∀ (r : Fin 2) (u v : Vertex), encode r u = encode r v → u = v := by
  decide +kernel

private theorem edges : ∀ (r : Fin 2) (u v : Vertex),
    hammingDist u v = 1 ↔ encode r v ∈ neighbors (bits 2) (encode r u) := by
  decide +kernel

private theorem first_edge : ∀ u v : Vertex, hammingDist u v = 1 →
    ∃ r : Fin 2, encode r v ^^^ encode r u = 1 := by
  decide +kernel

private theorem no_extension :
    extendsPath (bits 2) 2 1 (forbidden (bits 2) 0) = false := by
  decide +kernel

/-- The longest induced path in the 2-cube has at most 2 edges. -/
public theorem upper : UpperBound 2 2 :=
  upper_of_search (bits 2) encode (fun r _ _ => faithful r _ _) edges first_edge no_extension

end LeapsInBounds.Proofs.SnakeTwoUpper
