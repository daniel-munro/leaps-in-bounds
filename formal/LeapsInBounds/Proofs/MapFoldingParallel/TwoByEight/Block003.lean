module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block003 : List ℕ :=
  [5721456875680, 9041464358560, 10136681019040, 8285548996000, 9316341147040, 10411557807520, 7259051816320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block003_count : totals block003 = 234 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
