module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block051 : List ℕ :=
  [6894268816000, 1689051626080, 3888058038880, 6086811810400, 8285835061840, 9316627212880, 10411843873360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block051_count : totals block051 = 242 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
