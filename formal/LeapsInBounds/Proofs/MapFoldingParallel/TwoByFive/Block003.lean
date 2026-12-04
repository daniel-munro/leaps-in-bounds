module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive

def block003 : List ℕ :=
  [270640, 78880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block003_count : totals block003 = 46 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive
