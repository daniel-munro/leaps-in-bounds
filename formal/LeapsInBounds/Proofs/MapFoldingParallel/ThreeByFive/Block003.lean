module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block003 : List ℕ :=
  [632474113920, 168634423440, 237337122960, 305788164240, 645089466240, 177224357760,
   245927057280, 314378098560, 589254891120, 653679400560, 233093339280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block003_count : totals block003 = 272 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
