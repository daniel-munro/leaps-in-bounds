module
public import LeapsInBounds.Proofs.MapFoldingIntervals

/-! The normalized enumeration below is the existing verified computation
in the upstream StampFoldingEleven.lean by the Leaps in Bounds contributors
(MIT, copyright Daniel Munro). It is reproduced in a separate module so that
the prior certificate's transitive evidence hash is unchanged. We expose
the exact equality rather than only the already-known upper bound.
Credit is to the upstream computation and the prior enumerated stamp count,
not to this report as a new enumeration. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.Stamp11
open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals

private theorem normalized_count :
    countGaps ((schedule (rules 1 11) 1 10).map (·.map packRule)) 1 0 16 = 4210 := by
  decide +kernel

theorem exact_stamp_11 : count 1 11 = 46310 := by
  rw [count_intervals 1 11 (by decide) (by decide), normalized_count]

end LeapsInBounds.Proofs.BoundaryBand.Stamp11
