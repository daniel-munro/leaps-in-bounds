module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block052 : List ℕ :=
  [503625323280, 165143942160, 233846641680, 371284546320, 435709055760, 504160097040,
   233345421840, 302048121360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block052_count : totals block052 = 234 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
