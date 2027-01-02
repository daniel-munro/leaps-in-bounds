module
public import LeapsInBounds.Proofs.BandFourSix.ApplyWest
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

theorem lower_5_14 : LowerBound 5 14 3823149204000 :=
  from_5_14 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_5_15 : LowerBound 5 15 11427190068000 :=
  from_5_15 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_5_16 : LowerBound 5 16 36497674835200 :=
  from_5_16 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_5_17 : LowerBound 5 17 112357143484800 :=
  from_5_17 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_5_18 : LowerBound 5 18 364545550670400 :=
  from_5_18 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_6_16 : LowerBound 6 16 128068660340736 :=
  from_6_16 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_6_17 : LowerBound 6 17 394256039408640 :=
  from_6_17 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_6_18 : LowerBound 6 18 1279173488288256 :=
  from_6_18 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap


end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
