module
public import LeapsInBounds.Proofs.B410.Graphs

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
open Catalog Generate

theorem first8 : ∀ z < 3, run z (verify catalog11 11) (profile 8) = true := by
  intro z hz
  interval_cases z <;> decide +kernel
