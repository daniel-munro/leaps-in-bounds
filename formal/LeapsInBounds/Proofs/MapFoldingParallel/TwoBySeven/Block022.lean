module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block022 : List ℕ :=
  [843147088]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block022_count : totals block022 = 125 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
