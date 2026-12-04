module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block014 : List ℕ :=
  [1697915248]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block014_count : totals block014 = 178 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
