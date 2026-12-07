module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block020 : List ℕ :=
  [11584657494640, 3441688209280, 3647544649600, 4746787841920, 7083250042240, 2488155137920, 2560632711040]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block020_count : totals block020 = 188 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
