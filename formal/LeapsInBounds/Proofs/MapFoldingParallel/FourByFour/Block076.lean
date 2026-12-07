module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block076 : List ℕ :=
  [4579366884880, 5678878508560, 7121685525520, 1826274952480, 6224053023760, 11648578827280, 3442543842880, 6741078721840,
   4615069914640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block076_count : totals block076 = 200 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
