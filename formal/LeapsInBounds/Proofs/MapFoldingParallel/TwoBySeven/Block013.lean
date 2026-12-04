module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block013 : List ℕ :=
  [910500208]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block013_count : totals block013 = 52 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
