module
public import LeapsInBounds.Proofs.BandOverlapMeanders
public import LeapsInBounds.Proofs.BandTouch
public import LeapsInBounds.Proofs.MapFoldingSmall
public import LeapsInBounds.Proofs.BandStampSmall
public import LeapsInBounds.Proofs.BandStampExact9
public import LeapsInBounds.Proofs.BandStampExact10
public import LeapsInBounds.Proofs.BandStampExact11
public import LeapsInBounds.Proofs.StampFoldingSmall
public import LeapsInBounds.Proofs.MapFoldingThreeByThree
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

public import LeapsInBounds.Proofs.BandThreeSix
public import LeapsInBounds.Proofs.BandSeed12
public import LeapsInBounds.Proofs.BandSeed13

/-!
# Lower bounds from a three by six seed

The starting numbers are known exact counts. `BandThreeSix` checks the
larger seed in Lean, including the partition of its width-three search.
We use the two-end boundary-band lemmas of Tessera868, taking the better
direction and width at each stage. For disjoint bands the subtraction
needs an *upper* bound on the common core. We supply a checked equality,
never a feasible count used in the opposite direction. For overlapping
bands we bound the intersection by the two strips and fixed-end middle.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds.SixSeed
open LeapsInBounds.Folding
open LeapsInBounds.Proofs
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds
set_option maxHeartbeats 3000000

private theorem strip_2 : H 0 1 = 1 := H_exact_of_count 0 1 1 exact_stamp_2
private theorem strip_3 : H 0 2 = 2 := H_exact_of_count 0 2 2 exact_stamp_3
private theorem strip_4 : H 0 3 = 4 := H_exact_of_count 0 3 4 exact_stamp_4
private theorem strip_5 : H 0 4 = 10 := H_exact_of_count 0 4 10 exact_stamp_5
private theorem strip_6 : H 0 5 = 24 := H_exact_of_count 0 5 24 exact_stamp_6
private theorem strip_7 : H 0 6 = 66 := H_exact_of_count 0 6 66 exact_stamp_7
private theorem strip_8 : H 0 7 = 174 := H_exact_of_count 0 7 174 exact_stamp_8
private theorem strip_9 : H 0 8 = 504 := H_exact_of_count 0 8 504 Stamp9.exact_stamp_9
private theorem strip_10 : H 0 9 = 1406 := H_exact_of_count 0 9 1406 Stamp10.exact_stamp_10
private theorem strip_11 : H 0 10 = 4210 := H_exact_of_count 0 10 4210 Stamp11.exact_stamp_11
private theorem strip_12 : H 0 11 = 12198 := H_exact_of_count 0 11 12198 Stamp12.exact_stamp_12
private theorem strip_13 : H 0 12 = 37378 := H_exact_of_count 0 12 37378 Stamp13.exact_stamp_13

private theorem seed_3 : H 2 2 = 152 := H_exact_of_count 2 2 152 MapFoldingThreeByThree.exact_3_3
private theorem seed_4 : H 2 3 = 1296 := H_exact_of_count 2 3 1296 MapFoldingParallel.ThreeByFour.exact_3_4
private theorem seed_5 : H 2 4 = 13416 := H_exact_of_count 2 4 13416 MapFoldingParallel.ThreeByFive.exact_3_5
private theorem seed_6 : H 2 5 = 112024 := H_exact_of_count 2 5 112024 BandThreeSix.exact_3_6

private theorem h_3_7 : 394432 ≤ H 2 6 := by
  exact H_disjoint_general_from 2 5 1 112024 13416 2 394432 (by decide)
    (Nat.le_of_eq seed_6.symm) (Nat.le_of_eq seed_5) strip_3 (by decide)

private theorem h_3_8 : 1129632 ≤ H 2 7 := by
  exact H_disjoint_general_from 2 6 1 394432 112024 2 1129632 (by decide)
    h_3_7 (Nat.le_of_eq seed_6) strip_3 (by decide)

private theorem h_4_7 : 788864 ≤ H 3 6 := by
  rw [H_transpose 3 6]
  exact H_one_from 6 2 1 394432 2 788864 (by decide)
    (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_3.symm) (by decide)

private theorem h_3_9 : 2940800 ≤ H 2 8 := by
  exact H_disjoint_general_from 2 6 2 394432 13416 4 2940800 (by decide)
    h_3_7 (Nat.le_of_eq seed_5) strip_4 (by decide)

private theorem h_4_8 : 2259264 ≤ H 3 7 := by
  rw [H_transpose 3 7]
  exact H_one_from 7 2 1 1129632 2 2259264 (by decide)
    (by rw [H_transpose 7 2]; exact h_3_8) (Nat.le_of_eq strip_3.symm) (by decide)

private theorem h_5_7 : 3154928 ≤ H 4 6 := by
  rw [H_transpose 4 6]
  exact H_overlap_exact_from 6 2 2 394432 4 66 2 1 3154928
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_4.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_3) meander_upper_1 (by decide)

private theorem h_3_10 : 7759040 ≤ H 2 9 := by
  exact H_disjoint_general_from 2 6 3 394432 1296 10 7759040 (by decide)
    h_3_7 (Nat.le_of_eq seed_4) strip_5 (by decide)

private theorem h_5_8 : 9035664 ≤ H 4 7 := by
  rw [H_transpose 4 7]
  exact H_overlap_exact_from 7 2 2 1129632 4 174 2 1 9035664
    (by decide) (by decide) (by decide) (by rw [H_transpose 7 2]; exact h_3_8) (Nat.le_of_eq strip_4.symm)
    (by rw [H_transpose 7 0]; exact Nat.le_of_eq strip_8)
    (Nat.le_of_eq strip_3) meander_upper_1 (by decide)

private theorem h_6_7 : 7888112 ≤ H 5 6 := by
  rw [H_transpose 5 6]
  exact H_overlap_exact_from 6 2 3 394432 10 66 2 1 7888112
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_5.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_3) meander_upper_2 (by decide)

private theorem h_3_11 : 21251040 ≤ H 2 10 := by
  exact H_disjoint_general_from 2 7 3 1129632 13416 10 21251040 (by decide)
    h_3_8 (Nat.le_of_eq seed_5) strip_5 (by decide)

private theorem h_6_8 : 22591248 ≤ H 5 7 := by
  rw [H_transpose 5 7]
  exact H_overlap_exact_from 7 2 3 1129632 10 174 2 1 22591248
    (by decide) (by decide) (by decide) (by rw [H_transpose 7 2]; exact h_3_8) (Nat.le_of_eq strip_5.symm)
    (by rw [H_transpose 7 0]; exact Nat.le_of_eq strip_8)
    (Nat.le_of_eq strip_3) meander_upper_2 (by decide)

private theorem h_7_7 : 18931680 ≤ H 6 6 := by
  exact H_overlap_exact_from 6 2 4 394432 24 66 2 2 18931680
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_6.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_3) meander_upper_3 (by decide)

private theorem h_3_12 : 53475840 ≤ H 2 11 := by
  exact H_disjoint_general_from 2 7 4 1129632 1296 24 53475840 (by decide)
    h_3_8 (Nat.le_of_eq seed_4) strip_6 (by decide)

private theorem h_6_9 : 58811968 ≤ H 5 8 := by
  rw [H_transpose 5 8]
  exact H_overlap_exact_from 8 2 3 2940800 10 504 2 1 58811968
    (by decide) (by decide) (by decide) (by rw [H_transpose 8 2]; exact h_3_9) (Nat.le_of_eq strip_5.symm)
    (by rw [H_transpose 8 0]; exact Nat.le_of_eq strip_9)
    (Nat.le_of_eq strip_3) meander_upper_2 (by decide)

private theorem h_7_8 : 54219552 ≤ H 6 7 := by
  rw [H_transpose 6 7]
  exact H_overlap_exact_from 7 2 4 1129632 24 174 2 2 54219552
    (by decide) (by decide) (by decide) (by rw [H_transpose 7 2]; exact h_3_8) (Nat.le_of_eq strip_6.symm)
    (by rw [H_transpose 7 0]; exact Nat.le_of_eq strip_8)
    (Nat.le_of_eq strip_3) meander_upper_3 (by decide)

private theorem h_3_13 : 148449312 ≤ H 2 12 := by
  exact H_disjoint_general_from 2 7 5 1129632 152 66 148449312 (by decide)
    h_3_8 (Nat.le_of_eq seed_3) strip_7 (by decide)

private theorem h_5_11 : 169974640 ≤ H 4 10 := by
  rw [H_transpose 4 10]
  exact H_overlap_exact_from 10 2 2 21251040 4 4210 2 1 169974640
    (by decide) (by decide) (by decide) (by rw [H_transpose 10 2]; exact h_3_11) (Nat.le_of_eq strip_4.symm)
    (by rw [H_transpose 10 0]; exact Nat.le_of_eq strip_11)
    (Nat.le_of_eq strip_3) meander_upper_1 (by decide)

private theorem h_6_10 : 155169552 ≤ H 5 9 := by
  rw [H_transpose 5 9]
  exact H_overlap_exact_from 9 2 3 7759040 10 1406 2 1 155169552
    (by decide) (by decide) (by decide) (by rw [H_transpose 9 2]; exact h_3_10) (Nat.le_of_eq strip_5.symm)
    (by rw [H_transpose 9 0]; exact Nat.le_of_eq strip_10)
    (Nat.le_of_eq strip_3) meander_upper_2 (by decide)

private theorem h_7_9 : 151423344 ≤ H 6 8 := by
  exact H_overlap_exact_from 6 4 4 3154928 24 66 10 1 151423344
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_6.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_5) meander_upper_1 (by decide)

private theorem h_4_13 : 296898624 ≤ H 3 12 := by
  rw [H_transpose 3 12]
  exact H_one_from 12 2 1 148449312 2 296898624 (by decide)
    (by rw [H_transpose 12 2]; exact h_3_13) (Nat.le_of_eq strip_3.symm) (by decide)

private theorem h_5_12 : 427709136 ≤ H 4 11 := by
  rw [H_transpose 4 11]
  exact H_overlap_exact_from 11 2 2 53475840 4 12198 2 1 427709136
    (by decide) (by decide) (by decide) (by rw [H_transpose 11 2]; exact h_3_12) (Nat.le_of_eq strip_4.symm)
    (by rw [H_transpose 11 0]; exact Nat.le_of_eq strip_12)
    (Nat.le_of_eq strip_3) meander_upper_1 (by decide)

private theorem h_6_11 : 424987120 ≤ H 5 10 := by
  rw [H_transpose 5 10]
  exact H_overlap_exact_from 10 2 3 21251040 10 4210 2 1 424987120
    (by decide) (by decide) (by decide) (by rw [H_transpose 10 2]; exact h_3_11) (Nat.le_of_eq strip_5.symm)
    (by rw [H_transpose 10 0]; exact Nat.le_of_eq strip_11)
    (Nat.le_of_eq strip_3) meander_upper_2 (by decide)

private theorem h_7_10 : 416437296 ≤ H 6 9 := by
  exact H_overlap_exact_from 6 4 5 3154928 66 66 10 1 416437296
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_7.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_5) meander_upper_2 (by decide)

private theorem h_4_14 : 795140064 ≤ H 3 13 := by
  exact H_overlap_exact_from 3 6 7 788864 504 4 66 1 795140064
    (by decide) (by decide) (by decide) h_4_7 (Nat.le_of_eq strip_9.symm)
    (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_4)
    (Nat.le_of_eq strip_7) meander_upper_2 (by decide)

private theorem h_5_13 : 1187295472 ≤ H 4 12 := by
  rw [H_transpose 4 12]
  exact H_overlap_exact_from 12 2 2 148449312 4 37378 2 1 1187295472
    (by decide) (by decide) (by decide) (by rw [H_transpose 12 2]; exact h_3_13) (Nat.le_of_eq strip_4.symm)
    (by rw [H_transpose 12 0]; exact Nat.le_of_eq strip_13)
    (Nat.le_of_eq strip_3) meander_upper_1 (by decide)

private theorem h_6_12 : 1069419216 ≤ H 5 11 := by
  rw [H_transpose 5 11]
  exact H_overlap_exact_from 11 2 3 53475840 10 12198 2 1 1069419216
    (by decide) (by decide) (by decide) (by rw [H_transpose 11 2]; exact h_3_12) (Nat.le_of_eq strip_5.symm)
    (by rw [H_transpose 11 0]; exact Nat.le_of_eq strip_12)
    (Nat.le_of_eq strip_3) meander_upper_2 (by decide)

private theorem h_7_11 : 1109120608 ≤ H 6 10 := by
  exact H_overlap_exact_from 6 2 8 394432 1406 66 2 42 1109120608
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_10.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_3) meander_upper_7 (by decide)

private theorem h_3_16 : 3321065168 ≤ H 2 15 := by
  exact H_overlap_exact_from 2 6 9 394432 4210 2 66 3 3321065168
    (by decide) (by decide) (by decide) h_3_7 (Nat.le_of_eq strip_11.symm)
    (by rw [H_transpose 2 0]; exact Nat.le_of_eq strip_3)
    (Nat.le_of_eq strip_7) meander_upper_4 (by decide)

private theorem h_4_15 : 2277095904 ≤ H 3 14 := by
  exact H_overlap_exact_from 3 7 7 2259264 504 4 174 1 2277095904
    (by decide) (by decide) (by decide) h_4_8 (Nat.le_of_eq strip_9.symm)
    (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_4)
    (Nat.le_of_eq strip_8) meander_upper_1 (by decide)

private theorem h_5_14 : 3180080304 ≤ H 4 13 := by
  exact H_overlap_exact_from 4 6 7 3154928 504 10 66 1 3180080304
    (by decide) (by decide) (by decide) h_5_7 (Nat.le_of_eq strip_9.symm)
    (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_5)
    (Nat.le_of_eq strip_7) meander_upper_2 (by decide)

private theorem h_6_13 : 2968687216 ≤ H 5 12 := by
  rw [H_transpose 5 12]
  exact H_overlap_exact_from 12 2 3 148449312 10 37378 2 1 2968687216
    (by decide) (by decide) (by decide) (by rw [H_transpose 12 2]; exact h_3_13) (Nat.le_of_eq strip_5.symm)
    (by rw [H_transpose 12 0]; exact Nat.le_of_eq strip_13)
    (Nat.le_of_eq strip_3) meander_upper_2 (by decide)

private theorem h_7_12 : 3180127824 ≤ H 6 11 := by
  exact H_overlap_exact_from 6 4 7 3154928 504 66 10 3 3180127824
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_9.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_5) meander_upper_4 (by decide)

private theorem h_3_17 : 9622423680 ≤ H 2 16 := by
  exact H_overlap_exact_from 2 6 10 394432 12198 2 66 8 9622423680
    (by decide) (by decide) (by decide) h_3_7 (Nat.le_of_eq strip_12.symm)
    (by rw [H_transpose 2 0]; exact Nat.le_of_eq strip_3)
    (Nat.le_of_eq strip_7) meander_upper_5 (by decide)

private theorem h_4_16 : 6642130336 ≤ H 3 15 := by
  exact H_overlap_exact_from 3 6 9 788864 4210 4 66 3 6642130336
    (by decide) (by decide) (by decide) h_4_7 (Nat.le_of_eq strip_11.symm)
    (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_4)
    (Nat.le_of_eq strip_7) meander_upper_4 (by decide)

private theorem h_5_15 : 9107343792 ≤ H 4 14 := by
  exact H_overlap_exact_from 4 7 7 9035664 504 10 174 1 9107343792
    (by decide) (by decide) (by decide) h_5_8 (Nat.le_of_eq strip_9.symm)
    (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_5)
    (Nat.le_of_eq strip_8) meander_upper_1 (by decide)

private theorem h_6_14 : 7951007808 ≤ H 5 13 := by
  exact H_overlap_exact_from 5 6 7 7888112 504 24 66 1 7951007808
    (by decide) (by decide) (by decide) h_6_7 (Nat.le_of_eq strip_9.symm)
    (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_6)
    (Nat.le_of_eq strip_7) meander_upper_2 (by decide)

private theorem h_7_13 : 8871551936 ≤ H 6 12 := by
  exact H_overlap_exact_from 6 4 8 3154928 1406 66 10 8 8871551936
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_10.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_5) meander_upper_5 (by decide)

private theorem h_3_18 : 29485914656 ≤ H 2 17 := by
  exact H_overlap_exact_from 2 6 11 394432 37378 2 66 14 29485914656
    (by decide) (by decide) (by decide) h_3_7 (Nat.le_of_eq strip_13.symm)
    (by rw [H_transpose 2 0]; exact Nat.le_of_eq strip_3)
    (Nat.le_of_eq strip_7) meander_upper_6 (by decide)

private theorem h_4_17 : 19244847360 ≤ H 3 16 := by
  exact H_overlap_exact_from 3 6 10 788864 12198 4 66 8 19244847360
    (by decide) (by decide) (by decide) h_4_7 (Nat.le_of_eq strip_12.symm)
    (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_4)
    (Nat.le_of_eq strip_7) meander_upper_5 (by decide)

private theorem h_5_16 : 26564232400 ≤ H 4 15 := by
  exact H_overlap_exact_from 4 6 9 3154928 4210 10 66 3 26564232400
    (by decide) (by decide) (by decide) h_5_7 (Nat.le_of_eq strip_11.symm)
    (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_5)
    (Nat.le_of_eq strip_7) meander_upper_4 (by decide)

private theorem h_6_15 : 22770524736 ≤ H 5 14 := by
  exact H_overlap_exact_from 5 7 7 22591248 504 24 174 1 22770524736
    (by decide) (by decide) (by decide) h_6_8 (Nat.le_of_eq strip_9.symm)
    (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_6)
    (Nat.le_of_eq strip_8) meander_upper_1 (by decide)

private theorem h_7_14 : 26564308960 ≤ H 6 13 := by
  exact H_overlap_exact_from 6 4 9 3154928 4210 66 10 14 26564308960
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_11.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_5) meander_upper_6 (by decide)

private theorem h_4_18 : 58971829312 ≤ H 3 17 := by
  exact H_overlap_exact_from 3 6 11 788864 37378 4 66 14 58971829312
    (by decide) (by decide) (by decide) h_4_7 (Nat.le_of_eq strip_13.symm)
    (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_4)
    (Nat.le_of_eq strip_7) meander_upper_6 (by decide)

private theorem h_5_17 : 76966926528 ≤ H 4 16 := by
  exact H_overlap_exact_from 4 6 10 3154928 12198 10 66 8 76966926528
    (by decide) (by decide) (by decide) h_5_7 (Nat.le_of_eq strip_12.symm)
    (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_5)
    (Nat.le_of_eq strip_7) meander_upper_5 (by decide)

private theorem h_6_16 : 66417275776 ≤ H 5 15 := by
  exact H_overlap_exact_from 5 6 9 7888112 4210 24 66 3 66417275776
    (by decide) (by decide) (by decide) h_6_7 (Nat.le_of_eq strip_11.symm)
    (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_6)
    (Nat.le_of_eq strip_7) meander_upper_4 (by decide)

private theorem h_7_15 : 76967069088 ≤ H 6 14 := by
  exact H_overlap_exact_from 6 4 10 3154928 12198 66 10 42 76967069088
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_12.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_5) meander_upper_7 (by decide)

private theorem h_5_18 : 235848577888 ≤ H 4 17 := by
  exact H_overlap_exact_from 4 6 11 3154928 37378 10 66 14 235848577888
    (by decide) (by decide) (by decide) h_5_7 (Nat.le_of_eq strip_13.symm)
    (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_5)
    (Nat.le_of_eq strip_7) meander_upper_6 (by decide)

private theorem h_6_17 : 192436707648 ≤ H 5 16 := by
  exact H_overlap_exact_from 5 6 10 7888112 12198 24 66 8 192436707648
    (by decide) (by decide) (by decide) h_6_7 (Nat.le_of_eq strip_12.symm)
    (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_6)
    (Nat.le_of_eq strip_7) meander_upper_5 (by decide)

private theorem h_7_16 : 192437315904 ≤ H 6 15 := by
  exact H_overlap_exact_from 6 5 10 7888112 12198 66 24 14 192437315904
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 5]; exact h_6_7) (Nat.le_of_eq strip_12.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_6) meander_upper_6 (by decide)

private theorem h_6_18 : 589680773440 ≤ H 5 17 := by
  exact H_overlap_exact_from 5 6 11 7888112 37378 24 66 14 589680773440
    (by decide) (by decide) (by decide) h_6_7 (Nat.le_of_eq strip_13.symm)
    (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_6)
    (Nat.le_of_eq strip_7) meander_upper_6 (by decide)

private theorem h_7_17 : 589680507328 ≤ H 6 16 := by
  exact H_overlap_exact_from 6 5 11 7888112 37378 66 24 42 589680507328
    (by decide) (by decide) (by decide) (by rw [H_transpose 6 5]; exact h_6_7) (Nat.le_of_eq strip_13.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_6) meander_upper_7 (by decide)

private theorem h_7_18 : 1415248620192 ≤ H 6 17 := by
  exact H_overlap_exact_from 6 6 11 18931680 37378 66 66 14 1415248620192
    (by decide) (by decide) (by decide) h_7_7 (Nat.le_of_eq strip_13.symm)
    (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_7)
    (Nat.le_of_eq strip_7) meander_upper_6 (by decide)

theorem lower_3_16 : LowerBound 3 16 159411128064 :=
  lower_from_H 2 15 3321065168 159411128064 h_3_16 (by decide)

theorem lower_3_17 : LowerBound 3 17 490743607680 :=
  lower_from_H 2 16 9622423680 490743607680 h_3_17 (by decide)

theorem lower_3_18 : LowerBound 3 18 1592239391424 :=
  lower_from_H 2 17 29485914656 1592239391424 h_3_18 (by decide)

theorem lower_4_13 : LowerBound 4 13 15438728448 :=
  lower_from_H 3 12 296898624 15438728448 h_4_13 (by decide)

theorem lower_4_14 : LowerBound 4 14 44527843584 :=
  lower_from_H 3 13 795140064 44527843584 h_4_14 (by decide)

theorem lower_4_15 : LowerBound 4 15 136625754240 :=
  lower_from_H 3 14 2277095904 136625754240 h_4_15 (by decide)

theorem lower_4_16 : LowerBound 4 16 425096341504 :=
  lower_from_H 3 15 6642130336 425096341504 h_4_16 (by decide)

theorem lower_4_17 : LowerBound 4 17 1308649620480 :=
  lower_from_H 3 16 19244847360 1308649620480 h_4_17 (by decide)

theorem lower_4_18 : LowerBound 4 18 4245971710464 :=
  lower_from_H 3 17 58971829312 4245971710464 h_4_18 (by decide)

theorem lower_5_11 : LowerBound 5 11 9348605200 :=
  lower_from_H 4 10 169974640 9348605200 h_5_11 (by decide)

theorem lower_5_12 : LowerBound 5 12 25662548160 :=
  lower_from_H 4 11 427709136 25662548160 h_5_12 (by decide)

theorem lower_5_13 : LowerBound 5 13 77174205680 :=
  lower_from_H 4 12 1187295472 77174205680 h_5_13 (by decide)

theorem lower_5_14 : LowerBound 5 14 222605621280 :=
  lower_from_H 4 13 3180080304 222605621280 h_5_14 (by decide)

theorem lower_5_15 : LowerBound 5 15 683050784400 :=
  lower_from_H 4 14 9107343792 683050784400 h_5_15 (by decide)

theorem lower_5_16 : LowerBound 5 16 2125138592000 :=
  lower_from_H 4 15 26564232400 2125138592000 h_5_16 (by decide)

theorem lower_5_17 : LowerBound 5 17 6542188754880 :=
  lower_from_H 4 16 76966926528 6542188754880 h_5_17 (by decide)

theorem lower_5_18 : LowerBound 5 18 21226372009920 :=
  lower_from_H 4 17 235848577888 21226372009920 h_5_18 (by decide)

theorem lower_6_9 : LowerBound 6 9 3175846272 :=
  lower_from_H 5 8 58811968 3175846272 h_6_9 (by decide)

theorem lower_6_10 : LowerBound 6 10 9310173120 :=
  lower_from_H 5 9 155169552 9310173120 h_6_10 (by decide)

theorem lower_6_11 : LowerBound 6 11 28049149920 :=
  lower_from_H 5 10 424987120 28049149920 h_6_11 (by decide)

theorem lower_6_12 : LowerBound 6 12 76998183552 :=
  lower_from_H 5 11 1069419216 76998183552 h_6_12 (by decide)

theorem lower_6_13 : LowerBound 6 13 231557602848 :=
  lower_from_H 5 12 2968687216 231557602848 h_6_13 (by decide)

theorem lower_6_14 : LowerBound 6 14 667884655872 :=
  lower_from_H 5 13 7951007808 667884655872 h_6_14 (by decide)

theorem lower_6_15 : LowerBound 6 15 2049347226240 :=
  lower_from_H 5 14 22770524736 2049347226240 h_6_15 (by decide)

theorem lower_6_16 : LowerBound 6 16 6376058474496 :=
  lower_from_H 5 15 66417275776 6376058474496 h_6_16 (by decide)

theorem lower_6_17 : LowerBound 6 17 19628544180096 :=
  lower_from_H 5 16 192436707648 19628544180096 h_6_17 (by decide)

theorem lower_6_18 : LowerBound 6 18 63685523531520 :=
  lower_from_H 5 17 589680773440 63685523531520 h_6_18 (by decide)

theorem lower_7_8 : LowerBound 7 8 3036294912 :=
  lower_from_H 6 7 54219552 3036294912 h_7_8 (by decide)

theorem lower_7_9 : LowerBound 7 9 9539670672 :=
  lower_from_H 6 8 151423344 9539670672 h_7_9 (by decide)

theorem lower_7_10 : LowerBound 7 10 29150610720 :=
  lower_from_H 6 9 416437296 29150610720 h_7_10 (by decide)

theorem lower_7_11 : LowerBound 7 11 85402286816 :=
  lower_from_H 6 10 1109120608 85402286816 h_7_11 (by decide)

theorem lower_7_12 : LowerBound 7 12 267130737216 :=
  lower_from_H 6 11 3180127824 267130737216 h_7_12 (by decide)

theorem lower_7_13 : LowerBound 7 13 807311226176 :=
  lower_from_H 6 12 8871551936 807311226176 h_7_13 (by decide)

theorem lower_7_14 : LowerBound 7 14 2603302278080 :=
  lower_from_H 6 13 26564308960 2603302278080 h_7_14 (by decide)

theorem lower_7_15 : LowerBound 7 15 8081542254240 :=
  lower_from_H 6 14 76967069088 8081542254240 h_7_15 (by decide)

theorem lower_7_16 : LowerBound 7 16 21552979381248 :=
  lower_from_H 6 15 192437315904 21552979381248 h_7_16 (by decide)

theorem lower_7_17 : LowerBound 7 17 70171980372032 :=
  lower_from_H 6 16 589680507328 70171980372032 h_7_17 (by decide)

theorem lower_7_18 : LowerBound 7 18 178321326144192 :=
  lower_from_H 6 17 1415248620192 178321326144192 h_7_18 (by decide)

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.SixSeed
