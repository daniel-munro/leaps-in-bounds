module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix

def block002 : List ℕ :=
  [4272720]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block002_count : totals block002 = 38 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix
