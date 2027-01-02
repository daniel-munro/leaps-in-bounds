module
public import LeapsInBounds.Proofs.BandFourSix.ApplyThree
public import LeapsInBounds.Proofs.BandFourSix.Cap3_6
public import LeapsInBounds.Proofs.BandThreeSeven.Exact

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
open LeapsInBounds.Folding LeapsInBounds.Proofs LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Proofs.BandFourSix
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000

theorem lower_3_16 : LowerBound 3 16 562178201088 :=
  from_3_16 (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap3_6.cap

theorem lower_3_17 : LowerBound 3 17 1694606351520 :=
  from_3_17 (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap3_6.cap

theorem lower_3_18 : LowerBound 3 18 5210767806912 :=
  from_3_18 (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap3_6.cap


end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
