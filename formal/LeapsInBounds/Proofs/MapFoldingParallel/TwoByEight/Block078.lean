module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block078 : List ℕ :=
  [10412698642960, 8006778115600, 9101994776080, 11301001188880, 9042100114960, 10137316775440, 1315776854080, 2410993514560,
   3441785665600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block078_count : totals block078 = 228 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
