module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix

def block004 : List ℕ :=
  [3416400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block004_count : totals block004 = 86 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix
