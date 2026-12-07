module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block031 : List ℕ :=
  [1161176848]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block031_count : totals block031 = 194 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
