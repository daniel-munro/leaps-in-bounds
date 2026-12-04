module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block080 : List ℕ :=
  [5721607993360, 1542871144480, 5940648167440, 6971440318480, 8066656978960, 9041615476240, 10136832136720]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block080_count : totals block080 = 231 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
