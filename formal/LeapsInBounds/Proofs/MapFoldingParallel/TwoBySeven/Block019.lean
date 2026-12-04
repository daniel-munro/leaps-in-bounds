module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block019 : List ℕ :=
  [1984241968]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block019_count : totals block019 = 111 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
