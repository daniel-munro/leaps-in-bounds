module
public import LeapsInBounds.Proofs.BandFourSix.ApplyNarrow
public import LeapsInBounds.Proofs.BandFourSix.Cap4_5
public import LeapsInBounds.Proofs.BandFourSix.Exact

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
open LeapsInBounds.Folding LeapsInBounds.Proofs LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Proofs.BandFourSix
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000

theorem lower_4_18 : LowerBound 4 18 78440859154944 :=
  from_4_18 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap4_5.cap


end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
