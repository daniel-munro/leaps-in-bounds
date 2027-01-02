module
public import LeapsInBounds.Proofs.QuinaryMore.Plan
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Every quinary radius-four covering of length seven needs at least fourteen words. -/
theorem lower : LeapsInBounds.CoveringCode.LowerBound 5 7 4 14 := by
  intro C h
  by_contra! small
  obtain ⟨w,hw⟩ := rows_of_cover C h (by omega)
  obtain ⟨D,v,hd,hv⟩ := mixed_exists hw
  exact impossible start hd hv

#print axioms lower
end LeapsInBounds.Proofs.QuinaryMore
