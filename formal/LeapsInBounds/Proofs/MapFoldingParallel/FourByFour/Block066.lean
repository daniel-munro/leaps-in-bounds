module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block066 : List ℕ :=
  [9523387647760, 1316029487680, 11138333362480, 2488555559440, 10111836178960, 2561569995280, 3661081618960, 10184850614800,
   2634047568400, 3733559192080, 4832802384400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block066_count : totals block066 = 196 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
