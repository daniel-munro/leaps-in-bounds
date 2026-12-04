module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block015 : List ℕ :=
  [845627728]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block015_count : totals block015 = 112 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
