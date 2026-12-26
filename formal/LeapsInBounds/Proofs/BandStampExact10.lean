module
public import LeapsInBounds.Proofs.MapFoldingIntervals

/-! The normalized enumeration below is the existing verified computation
in the upstream StampFoldingTen.lean by the Leaps in Bounds contributors
(MIT, copyright Daniel Munro). It is reproduced in a separate module so that
the prior certificate's transitive evidence hash is unchanged. We expose
the exact equality rather than only the already-known upper bound.
Credit is to the upstream computation and the prior enumerated stamp count,
not to this report as a new enumeration. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.Stamp10
open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals

private theorem normalized_count :
    countGaps ((schedule (rules 1 10) 1 9).map (·.map packRule)) 1 0 16 = 1406 := by
  decide +kernel

theorem exact_stamp_10 : count 1 10 = 14060 := by
  rw [count_intervals 1 10 (by decide) (by decide), normalized_count]

end LeapsInBounds.Proofs.BoundaryBand.Stamp10
