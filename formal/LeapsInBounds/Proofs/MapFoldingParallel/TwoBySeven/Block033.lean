module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block033 : List ℕ :=
  [908543248]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block033_count : totals block033 = 18 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
