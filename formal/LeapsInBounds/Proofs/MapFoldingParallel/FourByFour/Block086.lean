module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block086 : List ℕ :=
  [9168046093360, 10267289285680, 9241060529200, 10340303721520, 10412781294640, 5817686390320, 8154148590640, 9253391782960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block086_count : totals block086 = 140 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
