module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block083 : List ℕ :=
  [7114967852080, 6981588984880, 7187445425200, 8286688617520, 5817652844080, 7260459861040, 8359703053360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block083_count : totals block083 = 180 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
