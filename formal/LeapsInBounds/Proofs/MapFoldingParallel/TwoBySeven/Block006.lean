module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block006 : List ℕ :=
  [1382105968, 592732528]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block006_count : totals block006 = 110 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
