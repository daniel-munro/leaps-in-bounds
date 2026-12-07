module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix

def block009 : List ℕ :=
  [2438160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block009_count : totals block009 = 38 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix
