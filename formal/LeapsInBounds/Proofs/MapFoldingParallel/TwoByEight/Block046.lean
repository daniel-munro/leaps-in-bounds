module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block046 : List ℕ :=
  [1315425393280, 2410642053760, 3441434204800, 7839194389120, 10038217640560, 2422721649280, 3453513800320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block046_count : totals block046 = 245 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
