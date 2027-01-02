module
public import LeapsInBounds.Proofs.BandFourSix.Work
public import LeapsInBounds.Proofs.BandTwoEndBounds

/-! Recheck the small one-dimensional counts with the shared enumerator. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
open LeapsInBounds.Proofs.BandThreeSeven
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
open LeapsInBounds.Proofs.BoundaryBand.TwoEnds

private theorem stamp (n v : ℕ) (h : 1 ≤ n) (b : n ≤ 64)
    (e : core ((schedule (rules 1 n) 1 (1*n-1)).map (·.map packRule)) 1 0 64 = v) :
    count 1 n = 1*n*v := by
  rw [count_intervals 1 n (by omega) (by omega),←maskedCount_eq,←quick_eq,←sparse_eq,←core_eq,e]

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

theorem strip_2 : H 0 1 = 1 :=
  H_exact_of_count 0 1 1 (stamp 2 1 (by decide) (by decide) (by decide +kernel))
theorem strip_3 : H 0 2 = 2 :=
  H_exact_of_count 0 2 2 (stamp 3 2 (by decide) (by decide) (by decide +kernel))
theorem strip_4 : H 0 3 = 4 :=
  H_exact_of_count 0 3 4 (stamp 4 4 (by decide) (by decide) (by decide +kernel))
theorem strip_5 : H 0 4 = 10 :=
  H_exact_of_count 0 4 10 (stamp 5 10 (by decide) (by decide) (by decide +kernel))
theorem strip_6 : H 0 5 = 24 :=
  H_exact_of_count 0 5 24 (stamp 6 24 (by decide) (by decide) (by decide +kernel))
theorem strip_7 : H 0 6 = 66 :=
  H_exact_of_count 0 6 66 (stamp 7 66 (by decide) (by decide) (by decide +kernel))
theorem strip_8 : H 0 7 = 174 :=
  H_exact_of_count 0 7 174 (stamp 8 174 (by decide) (by decide) (by decide +kernel))
theorem strip_9 : H 0 8 = 504 :=
  H_exact_of_count 0 8 504 (stamp 9 504 (by decide) (by decide) (by decide +kernel))
theorem strip_10 : H 0 9 = 1406 :=
  H_exact_of_count 0 9 1406 (stamp 10 1406 (by decide) (by decide) (by decide +kernel))
theorem strip_11 : H 0 10 = 4210 :=
  H_exact_of_count 0 10 4210 (stamp 11 4210 (by decide) (by decide) (by decide +kernel))
theorem strip_12 : H 0 11 = 12198 :=
  H_exact_of_count 0 11 12198 (stamp 12 12198 (by decide) (by decide) (by decide +kernel))
theorem strip_13 : H 0 12 = 37378 :=
  H_exact_of_count 0 12 37378 (stamp 13 37378 (by decide) (by decide) (by decide +kernel))
end LeapsInBounds.Proofs.BandFourSix
