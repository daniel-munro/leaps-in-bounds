module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block073 : List ℕ :=
  [1543374453280, 3742397704720, 5941151476240, 6971943627280, 8067160287760, 10266166700560, 8007265626640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block073_count : totals block073 = 219 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
