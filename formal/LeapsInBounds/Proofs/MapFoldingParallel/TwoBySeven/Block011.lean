module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block011 : List ℕ :=
  [1129718128]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block011_count : totals block011 = 89 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
