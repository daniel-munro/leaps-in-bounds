module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block095 : List ℕ :=
  [4026336182800, 11649616802320, 2411210643520, 8939274671920, 10038786295600, 3583736715280, 7912777488400, 5722627282960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block095_count : totals block095 = 189 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
