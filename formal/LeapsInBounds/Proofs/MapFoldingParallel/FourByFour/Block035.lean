module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block035 : List ℕ :=
  [4833777124000, 4906254697120, 6005497889440, 4979269132960, 6078512325280, 7178023948960, 3888362119840, 9316914516640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block035_count : totals block035 = 173 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
