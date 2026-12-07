module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block019 : List ℕ :=
  [3944198116000, 10467967111840, 4979269440160, 6078512632480, 8273240855200, 3888362427040, 10412131422880, 1762353619840,
   2861865243520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block019_count : totals block019 = 166 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
