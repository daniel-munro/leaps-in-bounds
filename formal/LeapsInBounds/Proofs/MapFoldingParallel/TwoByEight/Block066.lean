module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block066 : List ℕ :=
  [10175624276560, 2488154028640, 3583370689120, 4614162840160, 9011939863120, 3595450284640, 4626242435680]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block066_count : totals block066 = 194 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
