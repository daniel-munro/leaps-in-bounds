module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block021 : List ℕ :=
  [1093822288]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block021_count : totals block021 = 48 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
