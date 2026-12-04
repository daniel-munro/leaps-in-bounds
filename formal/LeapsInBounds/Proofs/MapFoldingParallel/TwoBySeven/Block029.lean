module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block029 : List ℕ :=
  [559302448]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block029_count : totals block029 = 184 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
