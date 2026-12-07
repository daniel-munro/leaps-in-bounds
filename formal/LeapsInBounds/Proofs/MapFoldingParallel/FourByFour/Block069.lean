module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block069 : List ℕ :=
  [5722878937360, 4769345866000, 4635966998800, 4841823439120, 5941066631440, 4914837874960, 6014081067280, 7113592690960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block069_count : totals block069 = 198 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
