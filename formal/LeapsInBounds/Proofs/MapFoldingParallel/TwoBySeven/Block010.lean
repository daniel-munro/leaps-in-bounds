module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block010 : List ℕ :=
  [1731346768]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block010_count : totals block010 = 184 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
