module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven

def block001 : List ℕ :=
  [557081968]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block001_count : totals block001 = 178 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
