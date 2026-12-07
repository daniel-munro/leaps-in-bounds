module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix

def block005 : List ℕ :=
  [4530480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block005_count : totals block005 = 109 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix
