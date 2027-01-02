module
public import LeapsInBounds.Proofs.BandFourSix.ApplySeparate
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

theorem lower_4_13 : LowerBound 4 13 325393470272 :=
  from_4_13 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap4_5.cap

theorem lower_4_14 : LowerBound 4 14 963540690112 :=
  from_4_14 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap4_5.cap

theorem lower_4_15 : LowerBound 4 15 2907499638240 :=
  from_4_15 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap4_5.cap

theorem lower_4_16 : LowerBound 4 16 8807284342272 :=
  from_4_16 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap4_5.cap

theorem lower_4_17 : LowerBound 4 17 27195569618848 :=
  from_4_17 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap4_5.cap

theorem lower_5_11 : LowerBound 5 11 148812295775 :=
  from_5_11 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_5_12 : LowerBound 5 12 433022904180 :=
  from_5_12 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_5_13 : LowerBound 5 13 1262513714800 :=
  from_5_13 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_6_9 : LowerBound 6 9 58202803692 :=
  from_6_9 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap3_6.cap (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_6_10 : LowerBound 6 10 169689452460 :=
  from_6_10 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap3_6.cap (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_6_11 : LowerBound 6 11 501120282960 :=
  from_6_11 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) Small.Cap3_6.cap (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_7_8 : LowerBound 7 8 66334535680 :=
  from_7_8 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_7_9 : LowerBound 7 9 201302615808 :=
  from_7_9 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_7_10 : LowerBound 7 10 599808581120 :=
  from_7_10 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_7_11 : LowerBound 7 11 1805378043392 :=
  from_7_11 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_7_12 : LowerBound 7 12 5417434401792 :=
  from_7_12 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_7_13 : LowerBound 7 13 16533551646976 :=
  from_7_13 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_7_14 : LowerBound 7 14 50574813022720 :=
  from_7_14 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_7_15 : LowerBound 7 15 157503931549440 :=
  from_7_15 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap

theorem lower_7_16 : LowerBound 7 16 440817629364224 :=
  from_7_16 (H_exact_of_count 3 5 3950372 BandFourSix.exact_4_6) (H_exact_of_count 2 6 1027744 BandThreeSeven.exact_3_7) Small.Cap4_5.cap


end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Linear
