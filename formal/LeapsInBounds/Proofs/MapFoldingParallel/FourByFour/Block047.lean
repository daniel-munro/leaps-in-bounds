module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block047 : List ℕ :=
  [7082998387840, 4613157320320, 3659624248960, 4832150320000, 4905164755840, 6004676379520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block047_count : totals block047 = 199 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
