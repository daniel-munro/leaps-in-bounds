module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block063 : List ℕ :=
  [7178301970960, 6152073214480, 7251316406800, 8350828030480, 6779424770320, 7878667962640, 8978179586320, 9523354101520,
   1316564138560, 11138868013360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block063_count : totals block063 = 191 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
