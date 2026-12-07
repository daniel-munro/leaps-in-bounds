module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block036 : List ℕ :=
  [1952785168]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block036_count : totals block036 = 52 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
