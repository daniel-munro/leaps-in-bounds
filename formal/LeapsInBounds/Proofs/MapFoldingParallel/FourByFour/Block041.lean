module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block041 : List ℕ :=
  [10412380873120, 1762603070080, 11584906944880, 3377548784800, 3922723300000, 4550074855840, 3596541784480, 3463162917280,
   3669019357600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block041_count : totals block041 = 191 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
