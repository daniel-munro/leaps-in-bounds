module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block085 : List ℕ :=
  [11212167411280, 5723482326880, 7922505582160, 9022017205840, 10121260398160, 6896008398640, 8068534469680]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block085_count : totals block085 = 183 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
