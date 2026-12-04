module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix

def block007 : List ℕ :=
  [3294480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block007_count : totals block007 = 86 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix
