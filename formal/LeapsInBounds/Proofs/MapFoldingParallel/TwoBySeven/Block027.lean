module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block027 : List ℕ :=
  [1129473808]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block027_count : totals block027 = 108 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
