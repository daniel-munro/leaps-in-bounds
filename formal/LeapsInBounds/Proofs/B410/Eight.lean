module
public import LeapsInBounds.Proofs.B410.EightA

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
open Catalog Generate

theorem profile8_checked : ∀ z < 6, run z (verify catalog11 11) (profile 8) = true := by
  intro z hz
  by_cases a : z < 3
  · exact first8 z a
  interval_cases z <;> decide +kernel
