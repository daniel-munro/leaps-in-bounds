module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block018 : List ℕ :=
  [1196826928]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block018_count : totals block018 = 48 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
