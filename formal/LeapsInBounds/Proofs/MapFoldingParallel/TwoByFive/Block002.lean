module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive

def block002 : List ℕ :=
  [143680, 205120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block002_count : totals block002 = 46 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive
