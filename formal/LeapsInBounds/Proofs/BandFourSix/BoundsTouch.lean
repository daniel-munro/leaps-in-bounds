module
public import LeapsInBounds.Proofs.BandFourSix.ApplyTouch
public import LeapsInBounds.Proofs.BandFourSix.Cap2_6
public import LeapsInBounds.Proofs.BandFourSix.Cap3_6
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

theorem lower_6_12 : LowerBound 6 12 1505521378944 :=
  from_6_12 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap2_6.cap (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_6_13 : LowerBound 6 13 4485613262832 :=
  from_6_13 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap2_6.cap Small.Cap3_6.cap (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_6_14 : LowerBound 6 14 13479431686560 :=
  from_6_14 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap2_6.cap Small.Cap3_6.cap (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_6_15 : LowerBound 6 15 41419924933680 :=
  from_6_15 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap2_6.cap Small.Cap3_6.cap (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap


end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
