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

/-! Numerical proofs from explicit exact kernel input counts and overlapping
full auxiliary-seam estimate, no registry-only assumptions. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds.OverlapMediumExamples
open LeapsInBounds.Folding
open LeapsInBounds.Proofs
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds
set_option maxHeartbeats 3000000

private theorem strip_ub_1 : count 1 1≤1 := StampFoldingSmall.upper_one

private theorem strip_root_2 : H 0 1 = 1 := H_exact_of_count 0 1 1 exact_stamp_2

private theorem strip_ub_2 : count 1 2≤2 := Nat.le_of_eq exact_stamp_2

private theorem strip_root_3 : H 0 2 = 2 := H_exact_of_count 0 2 2 exact_stamp_3

private theorem strip_ub_3 : count 1 3≤6 := Nat.le_of_eq exact_stamp_3

private theorem strip_root_4 : H 0 3 = 4 := H_exact_of_count 0 3 4 exact_stamp_4

private theorem strip_ub_4 : count 1 4≤16 := Nat.le_of_eq exact_stamp_4

private theorem strip_root_5 : H 0 4 = 10 := H_exact_of_count 0 4 10 exact_stamp_5

private theorem strip_ub_5 : count 1 5≤50 := Nat.le_of_eq exact_stamp_5

private theorem strip_root_6 : H 0 5 = 24 := H_exact_of_count 0 5 24 exact_stamp_6

private theorem strip_ub_6 : count 1 6≤144 := Nat.le_of_eq exact_stamp_6

private theorem strip_root_7 : H 0 6 = 66 := H_exact_of_count 0 6 66 exact_stamp_7

private theorem strip_ub_7 : count 1 7≤462 := Nat.le_of_eq exact_stamp_7

private theorem strip_root_8 : H 0 7 = 174 := H_exact_of_count 0 7 174 exact_stamp_8

private theorem strip_ub_8 : count 1 8≤1392 := Nat.le_of_eq exact_stamp_8

private theorem strip_root_9 : H 0 8 = 504 := H_exact_of_count 0 8 504 Stamp9.exact_stamp_9

private theorem strip_ub_9 : count 1 9≤4536 := Nat.le_of_eq Stamp9.exact_stamp_9

private theorem strip_root_10 : H 0 9 = 1406 := H_exact_of_count 0 9 1406 Stamp10.exact_stamp_10

private theorem strip_ub_10 : count 1 10≤14060 := Nat.le_of_eq Stamp10.exact_stamp_10

private theorem strip_root_11 : H 0 10 = 4210 := H_exact_of_count 0 10 4210 Stamp11.exact_stamp_11

private theorem strip_ub_11 : count 1 11≤46310 := Nat.le_of_eq Stamp11.exact_stamp_11

private theorem eqH_3_3 : H 2 2=152 := H_exact_of_count 2 2 152 MapFoldingThreeByThree.exact_3_3

private theorem h_3_3 : 152≤H 2 2 := Nat.le_of_eq eqH_3_3.symm

private theorem eqH_3_4 : H 2 3=1296 := H_exact_of_count 2 3 1296 MapFoldingParallel.ThreeByFour.exact_3_4

private theorem h_3_4 : 1296≤H 2 3 := Nat.le_of_eq eqH_3_4.symm

private theorem eqH_3_5 : H 2 4=13416 := H_exact_of_count 2 4 13416 MapFoldingParallel.ThreeByFive.exact_3_5

private theorem h_3_5 : 13416≤H 2 4 := Nat.le_of_eq eqH_3_5.symm

private theorem h_3_6 : 48480≤H 2 5 := by

  exact H_disjoint_general_from 2 4 1 13416 1296 2 48480 (by decide) h_3_5 (Nat.le_of_eq eqH_3_4) strip_root_3 (by decide)


private theorem h_3_7 : 140256≤H 2 6 := by

  exact H_disjoint_general_from 2 5 1 48480 13416 2 140256 (by decide) h_3_6 (Nat.le_of_eq eqH_3_5) strip_root_3 (by decide)


private theorem h_3_8 : 367104≤H 2 7 := by

  exact H_disjoint_general_from 2 5 2 48480 1296 4 367104 (by decide) h_3_6 (Nat.le_of_eq eqH_3_4) strip_root_4 (by decide)


private theorem h_4_6 : 96960≤H 3 5 := by

  rw [H_transpose 3 5]

  exact H_one_from 5 2 1 48480 2 96960 (by decide) (by rw [H_transpose 5 2]; exact h_3_6) (Nat.le_of_eq strip_root_3.symm) (by decide)


private theorem h_3_9 : 954400≤H 2 8 := by

  exact H_disjoint_general_from 2 5 3 48480 152 10 954400 (by decide) h_3_6 (Nat.le_of_eq eqH_3_3) strip_root_5 (by decide)


private theorem h_4_7 : 280512≤H 3 6 := by

  rw [H_transpose 3 6]

  exact H_one_from 6 2 1 140256 2 280512 (by decide) (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_root_3.symm) (by decide)


private theorem h_3_10 : 2675520≤H 2 9 := by

  exact H_disjoint_general_from 2 6 3 140256 1296 10 2675520 (by decide) h_3_7 (Nat.le_of_eq eqH_3_4) strip_root_5 (by decide)


private theorem h_5_6 : 387648≤H 4 5 := by

  rw [H_transpose 4 5]

  exact H_overlap_exact_from 5 2 2 48480 4 24 2 1 387648 (by decide) (by decide) (by decide) (by rw [H_transpose 5 2]; exact h_3_6) (Nat.le_of_eq strip_root_4.symm) (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_root_6) (Nat.le_of_eq strip_root_3) meander_upper_1 (by decide)


private theorem h_4_8 : 734208≤H 3 7 := by

  rw [H_transpose 3 7]

  exact H_one_from 7 2 1 367104 2 734208 (by decide) (by rw [H_transpose 7 2]; exact h_3_8) (Nat.le_of_eq strip_root_3.symm) (by decide)


private theorem h_3_11 : 6644736≤H 2 10 := by

  exact H_disjoint_general_from 2 6 4 140256 152 24 6644736 (by decide) h_3_7 (Nat.le_of_eq eqH_3_3) strip_root_6 (by decide)


private theorem h_5_7 : 1121520≤H 4 6 := by

  rw [H_transpose 4 6]

  exact H_overlap_exact_from 6 2 2 140256 4 66 2 1 1121520 (by decide) (by decide) (by decide) (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_root_4.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_3) meander_upper_1 (by decide)


private theorem h_4_9 : 1908800≤H 3 8 := by

  rw [H_transpose 3 8]

  exact H_one_from 8 2 1 954400 2 1908800 (by decide) (by rw [H_transpose 8 2]; exact h_3_9) (Nat.le_of_eq strip_root_3.symm) (by decide)


private theorem h_6_6 : 969408≤H 5 5 := by

  exact H_overlap_exact_from 5 2 3 48480 10 24 2 1 969408 (by decide) (by decide) (by decide) (by rw [H_transpose 5 2]; exact h_3_6) (Nat.le_of_eq strip_root_5.symm) (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_root_6) (Nat.le_of_eq strip_root_3) meander_upper_2 (by decide)


private theorem h_5_8 : 2935440≤H 4 7 := by

  rw [H_transpose 4 7]

  exact H_overlap_exact_from 7 2 2 367104 4 174 2 1 2935440 (by decide) (by decide) (by decide) (by rw [H_transpose 7 2]; exact h_3_8) (Nat.le_of_eq strip_root_4.symm) (by rw [H_transpose 7 0]; exact Nat.le_of_eq strip_root_8) (Nat.le_of_eq strip_root_3) meander_upper_1 (by decide)


private theorem h_6_7 : 2804592≤H 5 6 := by

  rw [H_transpose 5 6]

  exact H_overlap_exact_from 6 2 3 140256 10 66 2 1 2804592 (by decide) (by decide) (by decide) (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_root_5.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_3) meander_upper_2 (by decide)


private theorem h_5_9 : 7631168≤H 4 8 := by

  rw [H_transpose 4 8]

  exact H_overlap_exact_from 8 2 2 954400 4 504 2 1 7631168 (by decide) (by decide) (by decide) (by rw [H_transpose 8 2]; exact h_3_9) (Nat.le_of_eq strip_root_4.symm) (by rw [H_transpose 8 0]; exact Nat.le_of_eq strip_root_9) (Nat.le_of_eq strip_root_3) meander_upper_1 (by decide)


private theorem h_3_16 : 1180903248≤H 2 15 := by

  exact H_overlap_exact_from 2 6 9 140256 4210 2 66 3 1180903248 (by decide) (by decide) (by decide) h_3_7 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 2 0]; exact Nat.le_of_eq strip_root_3) (Nat.le_of_eq strip_root_7) meander_upper_4 (by decide)


private theorem h_6_8 : 7340688≤H 5 7 := by

  rw [H_transpose 5 7]

  exact H_overlap_exact_from 7 2 3 367104 10 174 2 1 7340688 (by decide) (by decide) (by decide) (by rw [H_transpose 7 2]; exact h_3_8) (Nat.le_of_eq strip_root_5.symm) (by rw [H_transpose 7 0]; exact Nat.le_of_eq strip_root_8) (Nat.le_of_eq strip_root_3) meander_upper_2 (by decide)


private theorem h_7_7 : 6731232≤H 6 6 := by

  exact H_overlap_exact_from 6 2 4 140256 24 66 2 2 6731232 (by decide) (by decide) (by decide) (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_root_6.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_3) meander_upper_3 (by decide)


private theorem h_3_17 : 3090773472≤H 2 16 := by

  exact H_overlap_exact_from 2 7 9 367104 4210 2 174 2 3090773472 (by decide) (by decide) (by decide) h_3_8 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 2 0]; exact Nat.le_of_eq strip_root_3) (Nat.le_of_eq strip_root_8) meander_upper_3 (by decide)


private theorem h_4_13 : 97726464≤H 3 12 := by

  exact H_overlap_exact_from 3 5 7 96960 504 4 24 2 97726464 (by decide) (by decide) (by decide) h_4_6 (Nat.le_of_eq strip_root_9.symm) (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_root_4) (Nat.le_of_eq strip_root_6) meander_upper_3 (by decide)


private theorem h_3_18 : 8035031936≤H 2 17 := by

  exact H_overlap_exact_from 2 8 9 954400 4210 2 504 1 8035031936 (by decide) (by decide) (by decide) h_3_9 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 2 0]; exact Nat.le_of_eq strip_root_3) (Nat.le_of_eq strip_root_9) meander_upper_2 (by decide)


private theorem h_6_9 : 19083968≤H 5 8 := by

  rw [H_transpose 5 8]

  exact H_overlap_exact_from 8 2 3 954400 10 504 2 1 19083968 (by decide) (by decide) (by decide) (by rw [H_transpose 8 2]; exact h_3_9) (Nat.le_of_eq strip_root_5.symm) (by rw [H_transpose 8 0]; exact Nat.le_of_eq strip_root_9) (Nat.le_of_eq strip_root_3) meander_upper_2 (by decide)


private theorem h_5_11 : 53124208≤H 4 10 := by

  rw [H_transpose 4 10]

  exact H_overlap_exact_from 10 2 2 6644736 4 4210 2 1 53124208 (by decide) (by decide) (by decide) (by rw [H_transpose 10 2]; exact h_3_11) (Nat.le_of_eq strip_root_4.symm) (by rw [H_transpose 10 0]; exact Nat.le_of_eq strip_root_11) (Nat.le_of_eq strip_root_3) meander_upper_1 (by decide)


private theorem h_4_14 : 282721248≤H 3 13 := by

  exact H_overlap_exact_from 3 6 7 280512 504 4 66 1 282721248 (by decide) (by decide) (by decide) h_4_7 (Nat.le_of_eq strip_root_9.symm) (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_root_4) (Nat.le_of_eq strip_root_7) meander_upper_2 (by decide)


private theorem h_7_8 : 18512208≤H 6 7 := by

  exact H_overlap_exact_from 6 2 5 140256 66 66 2 3 18512208 (by decide) (by decide) (by decide) (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_root_7.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_3) meander_upper_4 (by decide)


private theorem h_4_15 : 816366336≤H 3 14 := by

  exact H_overlap_exact_from 3 5 9 96960 4210 4 24 8 816366336 (by decide) (by decide) (by decide) h_4_6 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_root_4) (Nat.le_of_eq strip_root_6) meander_upper_5 (by decide)


private theorem h_5_12 : 134889984≤H 4 11 := by

  exact H_overlap_exact_from 4 5 6 387648 174 10 24 1 134889984 (by decide) (by decide) (by decide) h_5_6 (Nat.le_of_eq strip_root_8.symm) (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_root_5) (Nat.le_of_eq strip_root_6) meander_upper_2 (by decide)


private theorem h_6_10 : 53499152≤H 5 9 := by

  rw [H_transpose 5 9]

  exact H_overlap_exact_from 9 2 3 2675520 10 1406 2 1 53499152 (by decide) (by decide) (by decide) (by rw [H_transpose 9 2]; exact h_3_10) (Nat.le_of_eq strip_root_5.symm) (by rw [H_transpose 9 0]; exact Nat.le_of_eq strip_root_10) (Nat.le_of_eq strip_root_3) meander_upper_2 (by decide)


private theorem h_7_9 : 53819760≤H 6 8 := by

  exact H_overlap_exact_from 6 4 4 1121520 24 66 10 1 53819760 (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_root_6.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_5) meander_upper_1 (by decide)


private theorem h_4_16 : 2361806496≤H 3 15 := by

  exact H_overlap_exact_from 3 6 9 280512 4210 4 66 3 2361806496 (by decide) (by decide) (by decide) h_4_7 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_root_4) (Nat.le_of_eq strip_root_7) meander_upper_4 (by decide)


private theorem h_5_13 : 390726144≤H 4 12 := by

  exact H_overlap_exact_from 4 5 7 387648 504 10 24 2 390726144 (by decide) (by decide) (by decide) h_5_6 (Nat.le_of_eq strip_root_9.symm) (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_root_5) (Nat.le_of_eq strip_root_6) meander_upper_3 (by decide)


private theorem h_6_11 : 136317696≤H 5 10 := by

  exact H_overlap_exact_from 5 2 8 48480 1406 24 2 42 136317696 (by decide) (by decide) (by decide) (by rw [H_transpose 5 2]; exact h_3_6) (Nat.le_of_eq strip_root_10.symm) (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_root_6) (Nat.le_of_eq strip_root_3) meander_upper_7 (by decide)


private theorem h_4_17 : 6181546944≤H 3 16 := by

  exact H_overlap_exact_from 3 7 9 734208 4210 4 174 2 6181546944 (by decide) (by decide) (by decide) h_4_8 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_root_4) (Nat.le_of_eq strip_root_8) meander_upper_3 (by decide)


private theorem h_5_14 : 1130405040≤H 4 13 := by

  exact H_overlap_exact_from 4 6 7 1121520 504 10 66 1 1130405040 (by decide) (by decide) (by decide) h_5_7 (Nat.le_of_eq strip_root_9.symm) (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_root_5) (Nat.le_of_eq strip_root_7) meander_upper_2 (by decide)


private theorem h_7_10 : 148027440≤H 6 9 := by

  exact H_overlap_exact_from 6 4 5 1121520 66 66 10 1 148027440 (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_root_7.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_5) meander_upper_2 (by decide)


private theorem h_4_18 : 16070063872≤H 3 17 := by

  exact H_overlap_exact_from 3 8 9 1908800 4210 4 504 1 16070063872 (by decide) (by decide) (by decide) h_4_9 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 3 0]; exact Nat.le_of_eq strip_root_4) (Nat.le_of_eq strip_root_9) meander_upper_2 (by decide)


private theorem h_6_12 : 390734784≤H 5 11 := by

  exact H_overlap_exact_from 5 4 7 387648 504 24 10 3 390734784 (by decide) (by decide) (by decide) (by rw [H_transpose 5 4]; exact h_5_6) (Nat.le_of_eq strip_root_9.symm) (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_root_6) (Nat.le_of_eq strip_root_5) meander_upper_4 (by decide)


private theorem h_5_15 : 3263904000≤H 4 14 := by

  exact H_overlap_exact_from 4 5 9 387648 4210 10 24 8 3263904000 (by decide) (by decide) (by decide) h_5_6 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_root_5) (Nat.le_of_eq strip_root_6) meander_upper_5 (by decide)


private theorem h_7_11 : 394377696≤H 6 10 := by

  exact H_overlap_exact_from 6 2 8 140256 1406 66 2 42 394377696 (by decide) (by decide) (by decide) (by rw [H_transpose 6 2]; exact h_3_7) (Nat.le_of_eq strip_root_10.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_3) meander_upper_7 (by decide)


private theorem h_6_13 : 1090027776≤H 5 12 := by

  exact H_overlap_exact_from 5 4 8 387648 1406 24 10 8 1090027776 (by decide) (by decide) (by decide) (by rw [H_transpose 5 4]; exact h_5_6) (Nat.le_of_eq strip_root_10.symm) (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_root_6) (Nat.le_of_eq strip_root_5) meander_upper_5 (by decide)


private theorem h_5_16 : 9442937040≤H 4 15 := by

  exact H_overlap_exact_from 4 6 9 1121520 4210 10 66 3 9442937040 (by decide) (by decide) (by decide) h_5_7 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_root_5) (Nat.le_of_eq strip_root_7) meander_upper_4 (by decide)


private theorem h_6_14 : 3263928960≤H 5 13 := by

  exact H_overlap_exact_from 5 4 9 387648 4210 24 10 14 3263928960 (by decide) (by decide) (by decide) (by rw [H_transpose 5 4]; exact h_5_6) (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_root_6) (Nat.le_of_eq strip_root_5) meander_upper_6 (by decide)


private theorem h_7_12 : 1130452560≤H 6 11 := by

  exact H_overlap_exact_from 6 4 7 1121520 504 66 10 3 1130452560 (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_root_9.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_5) meander_upper_4 (by decide)


private theorem h_5_17 : 24715193760≤H 4 16 := by

  exact H_overlap_exact_from 4 7 9 2935440 4210 10 174 2 24715193760 (by decide) (by decide) (by decide) h_5_8 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_root_5) (Nat.le_of_eq strip_root_8) meander_upper_3 (by decide)


private theorem h_5_18 : 64249354240≤H 4 17 := by

  exact H_overlap_exact_from 4 8 9 7631168 4210 10 504 1 64249354240 (by decide) (by decide) (by decide) h_5_9 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 4 0]; exact Nat.le_of_eq strip_root_5) (Nat.le_of_eq strip_root_9) meander_upper_2 (by decide)


private theorem h_6_15 : 8162194176≤H 5 14 := by

  exact H_overlap_exact_from 5 5 9 969408 4210 24 24 8 8162194176 (by decide) (by decide) (by decide) h_6_6 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_root_6) (Nat.le_of_eq strip_root_6) meander_upper_5 (by decide)


private theorem h_7_13 : 3153608640≤H 6 12 := by

  exact H_overlap_exact_from 6 4 8 1121520 1406 66 10 8 3153608640 (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_root_10.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_5) meander_upper_5 (by decide)


private theorem h_6_16 : 23614037376≤H 5 15 := by

  exact H_overlap_exact_from 5 6 9 2804592 4210 24 66 3 23614037376 (by decide) (by decide) (by decide) h_6_7 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_root_6) (Nat.le_of_eq strip_root_7) meander_upper_4 (by decide)


private theorem h_7_14 : 9443013600≤H 6 13 := by

  exact H_overlap_exact_from 6 4 9 1121520 4210 66 10 14 9443013600 (by decide) (by decide) (by decide) (by rw [H_transpose 6 4]; exact h_5_7) (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_5) meander_upper_6 (by decide)


private theorem h_6_17 : 61805686464≤H 5 16 := by

  exact H_overlap_exact_from 5 7 9 7340688 4210 24 174 2 61805686464 (by decide) (by decide) (by decide) h_6_8 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_root_6) (Nat.le_of_eq strip_root_8) meander_upper_3 (by decide)


private theorem h_7_15 : 23614056384≤H 6 14 := by

  exact H_overlap_exact_from 6 5 9 2804592 4210 66 24 8 23614056384 (by decide) (by decide) (by decide) (by rw [H_transpose 6 5]; exact h_6_7) (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_6) meander_upper_5 (by decide)


private theorem h_6_18 : 160674817792≤H 5 17 := by

  exact H_overlap_exact_from 5 8 9 19083968 4210 24 504 1 160674817792 (by decide) (by decide) (by decide) h_6_9 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 5 0]; exact Nat.le_of_eq strip_root_6) (Nat.le_of_eq strip_root_9) meander_upper_2 (by decide)


private theorem h_7_16 : 56675248464≤H 6 15 := by

  exact H_overlap_exact_from 6 6 9 6731232 4210 66 66 3 56675248464 (by decide) (by decide) (by decide) h_7_7 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_7) meander_upper_4 (by decide)


private theorem h_7_17 : 155864798496≤H 6 16 := by

  exact H_overlap_exact_from 6 7 9 18512208 4210 66 174 2 155864798496 (by decide) (by decide) (by decide) h_7_8 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_8) meander_upper_3 (by decide)


private theorem h_7_18 : 453128849088≤H 6 17 := by

  exact H_overlap_exact_from 6 8 9 53819760 4210 66 504 1 453128849088 (by decide) (by decide) (by decide) h_7_9 (Nat.le_of_eq strip_root_11.symm) (by rw [H_transpose 6 0]; exact Nat.le_of_eq strip_root_7) (Nat.le_of_eq strip_root_9) meander_upper_2 (by decide)


theorem example_3_16 : LowerBound 3 16 56683355904 := by
  exact lower_from_H 2 15 1180903248 56683355904 h_3_16 (by decide)

theorem example_3_17 : LowerBound 3 17 157629447072 := by
  exact lower_from_H 2 16 3090773472 157629447072 h_3_17 (by decide)

theorem example_3_18 : LowerBound 3 18 433891724544 := by
  exact lower_from_H 2 17 8035031936 433891724544 h_3_18 (by decide)

theorem example_4_13 : LowerBound 4 13 5081776128 := by
  exact lower_from_H 3 12 97726464 5081776128 h_4_13 (by decide)

theorem example_4_14 : LowerBound 4 14 15832389888 := by
  exact lower_from_H 3 13 282721248 15832389888 h_4_14 (by decide)

theorem example_4_15 : LowerBound 4 15 48981980160 := by
  exact lower_from_H 3 14 816366336 48981980160 h_4_15 (by decide)

theorem example_4_16 : LowerBound 4 16 151155615744 := by
  exact lower_from_H 3 15 2361806496 151155615744 h_4_16 (by decide)

theorem example_4_17 : LowerBound 4 17 420345192192 := by
  exact lower_from_H 3 16 6181546944 420345192192 h_4_17 (by decide)

theorem example_4_18 : LowerBound 4 18 1157044598784 := by
  exact lower_from_H 3 17 16070063872 1157044598784 h_4_18 (by decide)

theorem example_5_11 : LowerBound 5 11 2921831440 := by
  exact lower_from_H 4 10 53124208 2921831440 h_5_11 (by decide)

theorem example_5_12 : LowerBound 5 12 8093399040 := by
  exact lower_from_H 4 11 134889984 8093399040 h_5_12 (by decide)

theorem example_5_13 : LowerBound 5 13 25397199360 := by
  exact lower_from_H 4 12 390726144 25397199360 h_5_13 (by decide)

theorem example_5_14 : LowerBound 5 14 79128352800 := by
  exact lower_from_H 4 13 1130405040 79128352800 h_5_14 (by decide)

theorem example_5_15 : LowerBound 5 15 244792800000 := by
  exact lower_from_H 4 14 3263904000 244792800000 h_5_15 (by decide)

theorem example_5_16 : LowerBound 5 16 755434963200 := by
  exact lower_from_H 4 15 9442937040 755434963200 h_5_16 (by decide)

theorem example_5_17 : LowerBound 5 17 2100791469600 := by
  exact lower_from_H 4 16 24715193760 2100791469600 h_5_17 (by decide)

theorem example_5_18 : LowerBound 5 18 5782441881600 := by
  exact lower_from_H 4 17 64249354240 5782441881600 h_5_18 (by decide)

theorem example_6_9 : LowerBound 6 9 1030534272 := by
  exact lower_from_H 5 8 19083968 1030534272 h_6_9 (by decide)

theorem example_6_10 : LowerBound 6 10 3209949120 := by
  exact lower_from_H 5 9 53499152 3209949120 h_6_10 (by decide)

theorem example_6_11 : LowerBound 6 11 8996967936 := by
  exact lower_from_H 5 10 136317696 8996967936 h_6_11 (by decide)

theorem example_6_12 : LowerBound 6 12 28132904448 := by
  exact lower_from_H 5 11 390734784 28132904448 h_6_12 (by decide)

theorem example_6_13 : LowerBound 6 13 85022166528 := by
  exact lower_from_H 5 12 1090027776 85022166528 h_6_13 (by decide)

theorem example_6_14 : LowerBound 6 14 274170032640 := by
  exact lower_from_H 5 13 3263928960 274170032640 h_6_14 (by decide)

theorem example_6_15 : LowerBound 6 15 734597475840 := by
  exact lower_from_H 5 14 8162194176 734597475840 h_6_15 (by decide)

theorem example_6_16 : LowerBound 6 16 2266947588096 := by
  exact lower_from_H 5 15 23614037376 2266947588096 h_6_16 (by decide)

theorem example_6_17 : LowerBound 6 17 6304180019328 := by
  exact lower_from_H 5 16 61805686464 6304180019328 h_6_17 (by decide)

theorem example_6_18 : LowerBound 6 18 17352880321536 := by
  exact lower_from_H 5 17 160674817792 17352880321536 h_6_18 (by decide)

theorem example_7_8 : LowerBound 7 8 1036683648 := by
  exact lower_from_H 6 7 18512208 1036683648 h_7_8 (by decide)

theorem example_7_9 : LowerBound 7 9 3390644880 := by
  exact lower_from_H 6 8 53819760 3390644880 h_7_9 (by decide)

theorem example_7_10 : LowerBound 7 10 10361920800 := by
  exact lower_from_H 6 9 148027440 10361920800 h_7_10 (by decide)

theorem example_7_11 : LowerBound 7 11 30367082592 := by
  exact lower_from_H 6 10 394377696 30367082592 h_7_11 (by decide)

theorem example_7_12 : LowerBound 7 12 94958015040 := by
  exact lower_from_H 6 11 1130452560 94958015040 h_7_12 (by decide)

theorem example_7_13 : LowerBound 7 13 286978386240 := by
  exact lower_from_H 6 12 3153608640 286978386240 h_7_13 (by decide)

theorem example_7_14 : LowerBound 7 14 925415332800 := by
  exact lower_from_H 6 13 9443013600 925415332800 h_7_14 (by decide)

theorem example_7_15 : LowerBound 7 15 2479475920320 := by
  exact lower_from_H 6 14 23614056384 2479475920320 h_7_15 (by decide)

theorem example_7_16 : LowerBound 7 16 6347627827968 := by
  exact lower_from_H 6 15 56675248464 6347627827968 h_7_16 (by decide)

theorem example_7_17 : LowerBound 7 17 18547911021024 := by
  exact lower_from_H 6 16 155864798496 18547911021024 h_7_17 (by decide)

theorem example_7_18 : LowerBound 7 18 57094234985088 := by
  exact lower_from_H 6 17 453128849088 57094234985088 h_7_18 (by decide)


end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.OverlapMediumExamples
