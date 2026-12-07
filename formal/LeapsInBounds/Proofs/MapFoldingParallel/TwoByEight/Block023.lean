module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block023 : List ℕ :=
  [3442859144320, 1591727121280, 2686943781760, 3661902279040, 4757118939520, 5787911090560, 10185688113520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block023_count : totals block023 = 201 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
