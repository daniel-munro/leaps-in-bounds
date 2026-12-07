module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block079 : List ℕ :=
  [7839562688560, 2488302925840, 3583519586320, 4614311737360, 6813065508880, 3595599181840, 4626391332880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block079_count : totals block079 = 208 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
