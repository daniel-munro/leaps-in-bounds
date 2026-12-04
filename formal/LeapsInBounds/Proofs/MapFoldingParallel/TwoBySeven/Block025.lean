module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block025 : List ℕ :=
  [592733968]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block025_count : totals block025 = 178 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
