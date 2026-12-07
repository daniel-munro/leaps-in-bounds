module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block023 : List ℕ :=
  [874604368]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block023_count : totals block023 = 111 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
