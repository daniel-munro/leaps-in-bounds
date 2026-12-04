module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block035 : List ℕ :=
  [2424066175360, 3454858326400, 4550074986880, 11146858422640, 2625644425600, 3720861086080, 11348436672880, 3660966424960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block035_count : totals block035 = 195 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
