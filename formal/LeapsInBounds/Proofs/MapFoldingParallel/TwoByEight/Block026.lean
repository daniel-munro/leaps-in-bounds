module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block026 : List ℕ :=
  [9523673842000, 10618890502480, 11649682653520, 3596876325280, 4627668476320, 5722885136800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block026_count : totals block026 = 214 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
