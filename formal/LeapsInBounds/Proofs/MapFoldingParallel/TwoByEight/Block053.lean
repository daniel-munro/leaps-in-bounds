module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block053 : List ℕ :=
  [7929669458560, 10128692710000, 1607478712960, 6005238897280, 7100455557760, 8131247708800, 10330270960240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block053_count : totals block053 = 225 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
