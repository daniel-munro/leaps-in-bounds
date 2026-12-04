module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive

def block004 : List ℕ :=
  [144400, 205840]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block004_count : totals block004 = 46 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive
