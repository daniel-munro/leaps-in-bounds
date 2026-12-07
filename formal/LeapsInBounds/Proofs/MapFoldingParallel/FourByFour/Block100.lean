module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block100 : List ℕ :=
  [7324851262480, 8424094454800, 10618822677520, 3442258642240, 5641281897520, 4614784714000, 6057591730960, 7156834923280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block100_count : totals block100 = 179 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
