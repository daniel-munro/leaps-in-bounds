module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block036 : List ℕ :=
  [4756183085440, 5786975236480, 10184752259440, 4768262680960, 5799054832000, 6894271492480, 9093294743920, 3888060715360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block036_count : totals block036 = 233 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
