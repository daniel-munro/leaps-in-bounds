module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block021 : List ℕ :=
  [426612658800, 564051546720, 354168640320, 422871339840, 491322381120, 298334065200,
   362758574640, 431461274160, 499912315440, 79326254160, 143750763600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block021_count : totals block021 = 239 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
