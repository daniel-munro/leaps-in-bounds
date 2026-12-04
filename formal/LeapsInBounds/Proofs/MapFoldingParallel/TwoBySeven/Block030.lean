module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block030 : List ℕ :=
  [1129719568]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block030_count : totals block030 = 92 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
