module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix

def block006 : List ℕ :=
  [2180400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block006_count : totals block006 = 109 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix
