module
public import LeapsInBounds.Proofs.MapFoldingIntervals

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand
open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals
set_option maxHeartbeats 0
theorem exact_stamp_2 : count 1 2 = 2 := by
  rw [count_intervals 1 2 (by decide) (by decide)]
  decide +kernel
theorem exact_stamp_3 : count 1 3 = 6 := by
  rw [count_intervals 1 3 (by decide) (by decide)]
  decide +kernel
theorem exact_stamp_4 : count 1 4 = 16 := by
  rw [count_intervals 1 4 (by decide) (by decide)]
  decide +kernel
theorem exact_stamp_5 : count 1 5 = 50 := by
  rw [count_intervals 1 5 (by decide) (by decide)]
  decide +kernel
theorem exact_stamp_6 : count 1 6 = 144 := by
  rw [count_intervals 1 6 (by decide) (by decide)]
  decide +kernel
theorem exact_stamp_7 : count 1 7 = 462 := by
  rw [count_intervals 1 7 (by decide) (by decide)]
  decide +kernel
theorem exact_stamp_8 : count 1 8 = 1392 := by
  rw [count_intervals 1 8 (by decide) (by decide)]
  decide +kernel

end LeapsInBounds.Proofs.BoundaryBand
