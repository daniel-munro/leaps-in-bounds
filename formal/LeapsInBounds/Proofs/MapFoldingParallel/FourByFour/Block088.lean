module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block088 : List ℕ :=
  [4627695577360, 6822423800080, 7921666992400, 2432969320720, 8956738316560, 6959862622480, 8059105814800, 8264962255120,
   9501912831760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block088_count : totals block088 = 150 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
