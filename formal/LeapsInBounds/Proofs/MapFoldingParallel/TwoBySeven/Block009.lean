module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block009 : List ℕ :=
  [1160929648]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block009_count : totals block009 = 92 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
