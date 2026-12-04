module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block028 : List ℕ :=
  [1160931088]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block028_count : totals block028 = 89 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
