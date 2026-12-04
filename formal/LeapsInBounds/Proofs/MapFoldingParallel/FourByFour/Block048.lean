module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block048 : List ℕ :=
  [3878667572320, 7177202451280, 1688517366880, 2787760559200, 9316093018960, 11510821241680, 3822831883360, 7121366762320,
   1825956189280, 2925199381600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block048_count : totals block048 = 166 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
