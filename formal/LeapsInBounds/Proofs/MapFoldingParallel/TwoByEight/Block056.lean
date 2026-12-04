module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block056 : List ℕ :=
  [10275292006960, 1754078009920, 8350861445680, 9446078106160, 10476870257200, 1315711720000, 2410928380480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block056_count : totals block056 = 220 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
