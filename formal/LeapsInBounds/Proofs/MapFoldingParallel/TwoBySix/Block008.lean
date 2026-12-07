module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix

def block008 : List ℕ :=
  [3417360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block008_count : totals block008 = 119 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix
