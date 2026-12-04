module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block016 : List ℕ :=
  [1416044848]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block016_count : totals block016 = 111 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
