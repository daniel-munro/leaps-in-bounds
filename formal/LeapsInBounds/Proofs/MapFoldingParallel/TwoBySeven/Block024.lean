module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block024 : List ℕ :=
  [1445021488]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block024_count : totals block024 = 112 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
