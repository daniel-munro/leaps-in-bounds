module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block002 : List ℕ :=
  [588539248]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block002_count : totals block002 = 108 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
