module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block012 : List ℕ :=
  [1161175408]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block012_count : totals block012 = 108 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
