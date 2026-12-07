module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix

def block010 : List ℕ :=
  [5514000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block010_count : totals block010 = 86 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix
