module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block064 : List ℕ :=
  [2489090210320, 10112370829840, 4627980778000, 6822709000720, 7922220624400, 9021463816720, 2433254521360, 10056535140880,
   6960147823120, 8059659446800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block064_count : totals block064 = 176 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
