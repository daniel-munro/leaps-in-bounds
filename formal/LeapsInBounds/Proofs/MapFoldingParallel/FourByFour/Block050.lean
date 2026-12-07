module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block050 : List ℕ :=
  [3661218079360, 3734232515200, 4833744138880, 3806710088320, 4906221712000, 6005464904320, 2780212904800, 7177990976080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block050_count : totals block050 = 163 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
