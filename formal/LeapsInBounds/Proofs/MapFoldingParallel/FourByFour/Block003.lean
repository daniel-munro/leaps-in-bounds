module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block003 : List ℕ :=
  [5941066041760, 4914837285280, 6014080477600, 7113592101280, 4644556339360, 4850412779680, 5949655972000, 8286118172320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block003_count : totals block003 = 195 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
