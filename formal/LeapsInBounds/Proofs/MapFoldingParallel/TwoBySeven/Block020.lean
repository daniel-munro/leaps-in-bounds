module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block020 : List ℕ :=
  [306407248]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block020_count : totals block020 = 111 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
