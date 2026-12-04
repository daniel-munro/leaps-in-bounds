module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block055 : List ℕ :=
  [443861471760, 508285981200, 576988680720, 109106791200, 383983583760, 452434625040,
   521137324560, 563334247440, 632036946960, 567897649680, 636600349200, 568432423440,
   637135122960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block055_count : totals block055 = 309 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
