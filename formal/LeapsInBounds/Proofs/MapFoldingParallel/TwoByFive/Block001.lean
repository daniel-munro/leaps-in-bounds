module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive

def block001 : List ℕ :=
  [78400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block001_count : totals block001 = 30 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive
