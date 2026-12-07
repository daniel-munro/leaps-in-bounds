module

public import LeapsInBounds.Statements.Folding
import LeapsInBounds.Proofs.MapFoldingIntervals

/-!
# Upper bound for nine-stamp foldings

As in the eight-stamp certificate, creases on the same edge cannot cross.
The rectangular-map counting theorem fixes the first stamp at height zero
by cyclically shifting all heights. Its insertion search counts only valid
gaps for each next stamp and restores the nine choices of the original cut.
-/

namespace LeapsInBounds.Proofs.StampFoldingNine

open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals

private theorem first_at_zero :
    countGaps ((schedule (rules 1 9) 1 8).map (·.map packRule)) 1 0 16 = 504 := by
  decide +kernel

/-- A strip of nine stamps has at most 4,536 distinct stack orders. -/
public theorem upper_nine : StampUpperBound 9 4536 := by
  change count 1 9 ≤ 4536
  rw [count_intervals 1 9 (by decide) (by decide), first_at_zero]

end LeapsInBounds.Proofs.StampFoldingNine
