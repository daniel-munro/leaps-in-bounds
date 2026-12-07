module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block028 : List ℕ :=
  [6971864981920, 8067081642400, 2488806232480, 3584022892960, 4614815044000, 11211598479760, 4833855218080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block028_count : totals block028 = 232 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
