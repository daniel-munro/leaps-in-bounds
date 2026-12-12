module

public import LeapsInBounds.Proofs.UnitDistanceTen

namespace LeapsInBounds.Proofs.U11
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10

/-- Local restrictions at a vertex of degree at least five in a putative counterexample. -/
@[expose] public def LocalBound (s : Finset Plane) : Prop :=
  ∀ o ∈ s, 5 ≤ (near o s).card →
    (near o s).card = 5 ∧ unitPairs (near o s) = 3 ∧
    (∑ x ∈ near o s, (near x s).card) ≤ 21 ∧
    ((∃ y ∈ near o s, 5 ≤ (near y s).card) →
      ∀ x ∈ s, x ≠ o → dist o x ≠ 1 → (near x (near o s)).card = 2)

end LeapsInBounds.Proofs.U11
