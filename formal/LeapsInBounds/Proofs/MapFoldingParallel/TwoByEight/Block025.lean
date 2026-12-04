module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block025 : List ℕ :=
  [3888996569440, 8286773592400, 9317565743440, 10412782403920, 2725312156000, 10352887742800, 11448104403280, 2926890406240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block025_count : totals block025 = 221 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
