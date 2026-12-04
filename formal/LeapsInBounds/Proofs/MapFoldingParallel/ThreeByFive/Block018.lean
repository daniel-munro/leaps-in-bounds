module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block018 : List ℕ :=
  [315548316000, 452987203920, 521438245200, 590140944720, 654565454160, 86744012400,
   155446711920, 223897753200, 288322262640, 425760167280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block018_count : totals block018 = 261 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
