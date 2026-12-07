module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block017 : List ℕ :=
  [1447502128]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block017_count : totals block017 = 125 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
