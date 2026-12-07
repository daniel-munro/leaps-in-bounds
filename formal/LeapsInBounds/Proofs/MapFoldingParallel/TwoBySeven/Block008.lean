module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block008 : List ℕ :=
  [1129472368]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block008_count : totals block008 = 194 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
