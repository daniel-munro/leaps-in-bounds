module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block005 : List ℕ :=
  [1632781168]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block005_count : totals block005 = 186 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
