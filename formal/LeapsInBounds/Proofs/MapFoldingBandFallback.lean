module
public import LeapsInBounds.Proofs.BandLower
public import LeapsInBounds.Proofs.BandStampSmall
public import LeapsInBounds.Proofs.BandStampExact9
public import LeapsInBounds.Proofs.BandStampExact10
public import LeapsInBounds.Proofs.BandStampExact11

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.Fallback
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals
set_option maxHeartbeats 0

theorem exact_3_4 : count 3 4 = 15552 := by
  rw [count_intervals 3 4 (by decide) (by decide)]
  decide +kernel

theorem height_3 : LowerBound 3 4 15552 := Nat.le_of_eq exact_3_4.symm
theorem width_3_5 : LowerBound 3 5 38880 := by
  exact band_lower_from 2 3 1 15552 6 38880 (by decide) height_3 (Nat.le_of_eq exact_stamp_3.symm) (by decide +kernel)
theorem width_3_6 : LowerBound 3 6 93312 := by
  exact band_lower_from 2 3 2 15552 16 93312 (by decide) height_3 (Nat.le_of_eq exact_stamp_4.symm) (by decide +kernel)
theorem width_3_7 : LowerBound 3 7 272160 := by
  exact band_lower_from 2 3 3 15552 50 272160 (by decide) height_3 (Nat.le_of_eq exact_stamp_5.symm) (by decide +kernel)
theorem width_3_8 : LowerBound 3 8 746496 := by
  exact band_lower_from 2 3 4 15552 144 746496 (by decide) height_3 (Nat.le_of_eq exact_stamp_6.symm) (by decide +kernel)
theorem width_3_9 : LowerBound 3 9 2309472 := by
  exact band_lower_from 2 3 5 15552 462 2309472 (by decide) height_3 (Nat.le_of_eq exact_stamp_7.symm) (by decide +kernel)
theorem width_3_10 : LowerBound 3 10 6765120 := by
  exact band_lower_from 2 3 6 15552 1392 6765120 (by decide) height_3 (Nat.le_of_eq exact_stamp_8.symm) (by decide +kernel)
theorem width_3_11 : LowerBound 3 11 21555072 := by
  exact band_lower_from 2 3 7 15552 4536 21555072 (by decide) height_3 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp9.exact_stamp_9.symm) (by decide +kernel)
theorem width_3_12 : LowerBound 3 12 65598336 := by
  exact band_lower_from 2 3 8 15552 14060 65598336 (by decide) height_3 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp10.exact_stamp_10.symm) (by decide +kernel)
theorem width_3_13 : LowerBound 3 13 212790240 := by
  exact band_lower_from 2 3 9 15552 46310 212790240 (by decide) height_3 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_3_14 : LowerBound 3 14 458317440 := by
  exact band_lower_from 2 4 9 38880 46310 458317440 (by decide) width_3_5 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_3_15 : LowerBound 3 15 982108800 := by
  exact band_lower_from 2 5 9 93312 46310 982108800 (by decide) width_3_6 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_3_16 : LowerBound 3 16 2618956800 := by
  exact band_lower_from 2 6 9 272160 46310 2618956800 (by decide) width_3_7 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_3_17 : LowerBound 3 17 6678339840 := by
  exact band_lower_from 2 7 9 746496 46310 6678339840 (by decide) width_3_8 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_3_18 : LowerBound 3 18 19445754240 := by
  exact band_lower_from 2 8 9 2309472 46310 19445754240 (by decide) width_3_9 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem height_4 : LowerBound 4 4 41472 := by
  exact transpose_lower (band_lower_from 3 2 1 15552 6 41472 (by decide) (transpose_lower height_3) (Nat.le_of_eq exact_stamp_3.symm) (by decide +kernel))
theorem width_4_5 : LowerBound 4 5 103680 := by
  exact band_lower_from 3 3 1 41472 6 103680 (by decide) height_4 (Nat.le_of_eq exact_stamp_3.symm) (by decide +kernel)
theorem width_4_6 : LowerBound 4 6 248832 := by
  exact band_lower_from 3 3 2 41472 16 248832 (by decide) height_4 (Nat.le_of_eq exact_stamp_4.symm) (by decide +kernel)
theorem width_4_7 : LowerBound 4 7 725760 := by
  exact band_lower_from 3 3 3 41472 50 725760 (by decide) height_4 (Nat.le_of_eq exact_stamp_5.symm) (by decide +kernel)
theorem width_4_8 : LowerBound 4 8 1990656 := by
  exact band_lower_from 3 3 4 41472 144 1990656 (by decide) height_4 (Nat.le_of_eq exact_stamp_6.symm) (by decide +kernel)
theorem width_4_9 : LowerBound 4 9 6158592 := by
  exact band_lower_from 3 3 5 41472 462 6158592 (by decide) height_4 (Nat.le_of_eq exact_stamp_7.symm) (by decide +kernel)
theorem width_4_10 : LowerBound 4 10 18040320 := by
  exact band_lower_from 3 3 6 41472 1392 18040320 (by decide) height_4 (Nat.le_of_eq exact_stamp_8.symm) (by decide +kernel)
theorem width_4_11 : LowerBound 4 11 57480192 := by
  exact band_lower_from 3 3 7 41472 4536 57480192 (by decide) height_4 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp9.exact_stamp_9.symm) (by decide +kernel)
theorem width_4_12 : LowerBound 4 12 174928896 := by
  exact band_lower_from 3 3 8 41472 14060 174928896 (by decide) height_4 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp10.exact_stamp_10.symm) (by decide +kernel)
theorem width_4_13 : LowerBound 4 13 567440640 := by
  exact band_lower_from 3 3 9 41472 46310 567440640 (by decide) height_4 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_4_14 : LowerBound 4 14 1222179840 := by
  exact band_lower_from 3 4 9 103680 46310 1222179840 (by decide) width_4_5 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_4_15 : LowerBound 4 15 2618956800 := by
  exact band_lower_from 3 5 9 248832 46310 2618956800 (by decide) width_4_6 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_4_16 : LowerBound 4 16 6983884800 := by
  exact band_lower_from 3 6 9 725760 46310 6983884800 (by decide) width_4_7 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_4_17 : LowerBound 4 17 17808906240 := by
  exact band_lower_from 3 7 9 1990656 46310 17808906240 (by decide) width_4_8 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_4_18 : LowerBound 4 18 51855344640 := by
  exact band_lower_from 3 8 9 6158592 46310 51855344640 (by decide) width_4_9 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem height_5 : LowerBound 5 4 103680 := by
  exact transpose_lower (band_lower_from 3 2 2 15552 16 103680 (by decide) (transpose_lower height_3) (Nat.le_of_eq exact_stamp_4.symm) (by decide +kernel))
theorem width_5_5 : LowerBound 5 5 259200 := by
  exact band_lower_from 4 3 1 103680 6 259200 (by decide) height_5 (Nat.le_of_eq exact_stamp_3.symm) (by decide +kernel)
theorem width_5_6 : LowerBound 5 6 622080 := by
  exact band_lower_from 4 3 2 103680 16 622080 (by decide) height_5 (Nat.le_of_eq exact_stamp_4.symm) (by decide +kernel)
theorem width_5_7 : LowerBound 5 7 1814400 := by
  exact band_lower_from 4 3 3 103680 50 1814400 (by decide) height_5 (Nat.le_of_eq exact_stamp_5.symm) (by decide +kernel)
theorem width_5_8 : LowerBound 5 8 4976640 := by
  exact band_lower_from 4 3 4 103680 144 4976640 (by decide) height_5 (Nat.le_of_eq exact_stamp_6.symm) (by decide +kernel)
theorem width_5_9 : LowerBound 5 9 15396480 := by
  exact band_lower_from 4 3 5 103680 462 15396480 (by decide) height_5 (Nat.le_of_eq exact_stamp_7.symm) (by decide +kernel)
theorem width_5_10 : LowerBound 5 10 45100800 := by
  exact band_lower_from 4 3 6 103680 1392 45100800 (by decide) height_5 (Nat.le_of_eq exact_stamp_8.symm) (by decide +kernel)
theorem width_5_11 : LowerBound 5 11 143700480 := by
  exact band_lower_from 4 3 7 103680 4536 143700480 (by decide) height_5 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp9.exact_stamp_9.symm) (by decide +kernel)
theorem width_5_12 : LowerBound 5 12 437322240 := by
  exact band_lower_from 4 3 8 103680 14060 437322240 (by decide) height_5 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp10.exact_stamp_10.symm) (by decide +kernel)
theorem width_5_13 : LowerBound 5 13 1418601600 := by
  exact band_lower_from 4 3 9 103680 46310 1418601600 (by decide) height_5 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_5_14 : LowerBound 5 14 3055449600 := by
  exact band_lower_from 4 4 9 259200 46310 3055449600 (by decide) width_5_5 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_5_15 : LowerBound 5 15 6547392000 := by
  exact band_lower_from 4 5 9 622080 46310 6547392000 (by decide) width_5_6 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_5_16 : LowerBound 5 16 17459712000 := by
  exact band_lower_from 4 6 9 1814400 46310 17459712000 (by decide) width_5_7 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_5_17 : LowerBound 5 17 44522265600 := by
  exact band_lower_from 4 7 9 4976640 46310 44522265600 (by decide) width_5_8 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_5_18 : LowerBound 5 18 129638361600 := by
  exact band_lower_from 4 8 9 15396480 46310 129638361600 (by decide) width_5_9 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem height_6 : LowerBound 6 4 311040 := by
  exact transpose_lower (band_lower_from 3 2 3 15552 50 311040 (by decide) (transpose_lower height_3) (Nat.le_of_eq exact_stamp_5.symm) (by decide +kernel))
theorem width_6_5 : LowerBound 6 5 777600 := by
  exact band_lower_from 5 3 1 311040 6 777600 (by decide) height_6 (Nat.le_of_eq exact_stamp_3.symm) (by decide +kernel)
theorem width_6_6 : LowerBound 6 6 1866240 := by
  exact band_lower_from 5 3 2 311040 16 1866240 (by decide) height_6 (Nat.le_of_eq exact_stamp_4.symm) (by decide +kernel)
theorem width_6_7 : LowerBound 6 7 5443200 := by
  exact band_lower_from 5 3 3 311040 50 5443200 (by decide) height_6 (Nat.le_of_eq exact_stamp_5.symm) (by decide +kernel)
theorem width_6_8 : LowerBound 6 8 14929920 := by
  exact band_lower_from 5 3 4 311040 144 14929920 (by decide) height_6 (Nat.le_of_eq exact_stamp_6.symm) (by decide +kernel)
theorem width_6_9 : LowerBound 6 9 46189440 := by
  exact band_lower_from 5 3 5 311040 462 46189440 (by decide) height_6 (Nat.le_of_eq exact_stamp_7.symm) (by decide +kernel)
theorem width_6_10 : LowerBound 6 10 135302400 := by
  exact band_lower_from 5 3 6 311040 1392 135302400 (by decide) height_6 (Nat.le_of_eq exact_stamp_8.symm) (by decide +kernel)
theorem width_6_11 : LowerBound 6 11 431101440 := by
  exact band_lower_from 5 3 7 311040 4536 431101440 (by decide) height_6 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp9.exact_stamp_9.symm) (by decide +kernel)
theorem width_6_12 : LowerBound 6 12 1311966720 := by
  exact band_lower_from 5 3 8 311040 14060 1311966720 (by decide) height_6 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp10.exact_stamp_10.symm) (by decide +kernel)
theorem width_6_13 : LowerBound 6 13 4255804800 := by
  exact band_lower_from 5 3 9 311040 46310 4255804800 (by decide) height_6 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_6_14 : LowerBound 6 14 9166348800 := by
  exact band_lower_from 5 4 9 777600 46310 9166348800 (by decide) width_6_5 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_6_15 : LowerBound 6 15 19642176000 := by
  exact band_lower_from 5 5 9 1866240 46310 19642176000 (by decide) width_6_6 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_6_16 : LowerBound 6 16 52379136000 := by
  exact band_lower_from 5 6 9 5443200 46310 52379136000 (by decide) width_6_7 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_6_17 : LowerBound 6 17 133566796800 := by
  exact band_lower_from 5 7 9 14929920 46310 133566796800 (by decide) width_6_8 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_6_18 : LowerBound 6 18 388915084800 := by
  exact band_lower_from 5 8 9 46189440 46310 388915084800 (by decide) width_6_9 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem height_7 : LowerBound 7 4 870912 := by
  exact transpose_lower (band_lower_from 3 2 4 15552 144 870912 (by decide) (transpose_lower height_3) (Nat.le_of_eq exact_stamp_6.symm) (by decide +kernel))
theorem width_7_5 : LowerBound 7 5 2177280 := by
  exact band_lower_from 6 3 1 870912 6 2177280 (by decide) height_7 (Nat.le_of_eq exact_stamp_3.symm) (by decide +kernel)
theorem width_7_6 : LowerBound 7 6 5225472 := by
  exact band_lower_from 6 3 2 870912 16 5225472 (by decide) height_7 (Nat.le_of_eq exact_stamp_4.symm) (by decide +kernel)
theorem width_7_7 : LowerBound 7 7 15240960 := by
  exact band_lower_from 6 3 3 870912 50 15240960 (by decide) height_7 (Nat.le_of_eq exact_stamp_5.symm) (by decide +kernel)
theorem width_7_8 : LowerBound 7 8 41803776 := by
  exact band_lower_from 6 3 4 870912 144 41803776 (by decide) height_7 (Nat.le_of_eq exact_stamp_6.symm) (by decide +kernel)
theorem width_7_9 : LowerBound 7 9 129330432 := by
  exact band_lower_from 6 3 5 870912 462 129330432 (by decide) height_7 (Nat.le_of_eq exact_stamp_7.symm) (by decide +kernel)
theorem width_7_10 : LowerBound 7 10 378846720 := by
  exact band_lower_from 6 3 6 870912 1392 378846720 (by decide) height_7 (Nat.le_of_eq exact_stamp_8.symm) (by decide +kernel)
theorem width_7_11 : LowerBound 7 11 1207084032 := by
  exact band_lower_from 6 3 7 870912 4536 1207084032 (by decide) height_7 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp9.exact_stamp_9.symm) (by decide +kernel)
theorem width_7_12 : LowerBound 7 12 3673506816 := by
  exact band_lower_from 6 3 8 870912 14060 3673506816 (by decide) height_7 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp10.exact_stamp_10.symm) (by decide +kernel)
theorem width_7_13 : LowerBound 7 13 11916253440 := by
  exact band_lower_from 6 3 9 870912 46310 11916253440 (by decide) height_7 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_7_14 : LowerBound 7 14 25665776640 := by
  exact band_lower_from 6 4 9 2177280 46310 25665776640 (by decide) width_7_5 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_7_15 : LowerBound 7 15 54998092800 := by
  exact band_lower_from 6 5 9 5225472 46310 54998092800 (by decide) width_7_6 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_7_16 : LowerBound 7 16 146661580800 := by
  exact band_lower_from 6 6 9 15240960 46310 146661580800 (by decide) width_7_7 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_7_17 : LowerBound 7 17 373987031040 := by
  exact band_lower_from 6 7 9 41803776 46310 373987031040 (by decide) width_7_8 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem width_7_18 : LowerBound 7 18 1088962237440 := by
  exact band_lower_from 6 8 9 129330432 46310 1088962237440 (by decide) width_7_9 (Nat.le_of_eq LeapsInBounds.Proofs.BoundaryBand.Stamp11.exact_stamp_11.symm) (by decide +kernel)
theorem lower_3_16 : LowerBound 3 16 2618956800 := width_3_16
theorem lower_3_17 : LowerBound 3 17 6678339840 := width_3_17
theorem lower_3_18 : LowerBound 3 18 19445754240 := width_3_18
theorem lower_4_13 : LowerBound 4 13 567440640 := width_4_13
theorem lower_4_14 : LowerBound 4 14 1222179840 := width_4_14
theorem lower_4_15 : LowerBound 4 15 2618956800 := width_4_15
theorem lower_4_16 : LowerBound 4 16 6983884800 := width_4_16
theorem lower_4_17 : LowerBound 4 17 17808906240 := width_4_17
theorem lower_4_18 : LowerBound 4 18 51855344640 := width_4_18
theorem lower_5_11 : LowerBound 5 11 143700480 := width_5_11
theorem lower_5_12 : LowerBound 5 12 437322240 := width_5_12
theorem lower_5_13 : LowerBound 5 13 1418601600 := width_5_13
theorem lower_5_14 : LowerBound 5 14 3055449600 := width_5_14
theorem lower_5_15 : LowerBound 5 15 6547392000 := width_5_15
theorem lower_5_16 : LowerBound 5 16 17459712000 := width_5_16
theorem lower_5_17 : LowerBound 5 17 44522265600 := width_5_17
theorem lower_5_18 : LowerBound 5 18 129638361600 := width_5_18
theorem lower_6_9 : LowerBound 6 9 46189440 := width_6_9
theorem lower_6_10 : LowerBound 6 10 135302400 := width_6_10
theorem lower_6_11 : LowerBound 6 11 431101440 := width_6_11
theorem lower_6_12 : LowerBound 6 12 1311966720 := width_6_12
theorem lower_6_13 : LowerBound 6 13 4255804800 := width_6_13
theorem lower_6_14 : LowerBound 6 14 9166348800 := width_6_14
theorem lower_6_15 : LowerBound 6 15 19642176000 := width_6_15
theorem lower_6_16 : LowerBound 6 16 52379136000 := width_6_16
theorem lower_6_17 : LowerBound 6 17 133566796800 := width_6_17
theorem lower_6_18 : LowerBound 6 18 388915084800 := width_6_18
theorem lower_7_8 : LowerBound 7 8 41803776 := width_7_8
theorem lower_7_9 : LowerBound 7 9 129330432 := width_7_9
theorem lower_7_10 : LowerBound 7 10 378846720 := width_7_10
theorem lower_7_11 : LowerBound 7 11 1207084032 := width_7_11
theorem lower_7_12 : LowerBound 7 12 3673506816 := width_7_12
theorem lower_7_13 : LowerBound 7 13 11916253440 := width_7_13
theorem lower_7_14 : LowerBound 7 14 25665776640 := width_7_14
theorem lower_7_15 : LowerBound 7 15 54998092800 := width_7_15
theorem lower_7_16 : LowerBound 7 16 146661580800 := width_7_16
theorem lower_7_17 : LowerBound 7 17 373987031040 := width_7_17
theorem lower_7_18 : LowerBound 7 18 1088962237440 := width_7_18

end LeapsInBounds.Proofs.BoundaryBand.Fallback
