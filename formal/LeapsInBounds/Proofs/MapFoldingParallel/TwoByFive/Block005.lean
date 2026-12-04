module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive

def block005 : List ℕ :=
  [271120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block005_count : totals block005 = 30 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive
