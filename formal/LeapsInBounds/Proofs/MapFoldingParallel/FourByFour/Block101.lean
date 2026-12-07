module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block101 : List ℕ :=
  [8256346546960, 5787310785040, 5993167225360, 7092410417680, 4833777713680, 4906255286800, 6005498479120, 4979269722640,
   6078512914960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block101_count : totals block101 = 168 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
