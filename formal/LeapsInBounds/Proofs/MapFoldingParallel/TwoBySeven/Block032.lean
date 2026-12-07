module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block032 : List ℕ :=
  [910501648, 1697916688]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block032_count : totals block032 = 136 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
