module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block056 : List ℕ :=
  [487885988640, 556588688160, 625039729440, 496475922960, 565178622480, 633629663760,
   453239919120, 521942618640, 590393659920, 654818169360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block056_count : totals block056 = 216 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
