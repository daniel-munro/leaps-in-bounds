module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block035 : List ℕ :=
  [1165370128]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block035_count : totals block035 = 89 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
