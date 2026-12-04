module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block070 : List ℕ :=
  [4644556929040, 4850413369360, 5949656561680, 8286118762000, 2449830672400, 5679628253200, 6778871445520, 7878383069200,
   8423557584400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block070_count : totals block070 = 168 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
