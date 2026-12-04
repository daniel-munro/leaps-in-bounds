module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block056 : List ℕ :=
  [11211630540880, 5722945456480, 10120723527760, 6895471528240, 7994714720560, 9094226344240, 8067192293680, 9166703917360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block056_count : totals block056 = 194 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
