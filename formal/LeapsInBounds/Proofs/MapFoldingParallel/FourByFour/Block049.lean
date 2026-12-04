module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block049 : List ℕ :=
  [11648260064080, 3442225079680, 4885032096640, 5984543720320, 7083786912640, 2488692008320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block049_count : totals block049 = 191 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
