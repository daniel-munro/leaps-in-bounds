module
public import LeapsInBounds.Proofs.BandFourSix.ApplyEast
public import LeapsInBounds.Proofs.BandFourSix.Cap4_5
public import LeapsInBounds.Proofs.BandFourSix.Exact
public import LeapsInBounds.Proofs.BandThreeSeven.Exact

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
open LeapsInBounds.Folding LeapsInBounds.Proofs LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Proofs.BandFourSix
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000

theorem lower_7_17 : LowerBound 7 17 1409459645242880 :=
  from_7_17 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_7_18 : LowerBound 7 18 4163841835876800 :=
  from_7_18 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap


end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
