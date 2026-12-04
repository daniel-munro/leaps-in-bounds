module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block011 : List ℕ :=
  [431463338640, 499914379920, 637353267840, 427219554960, 495670596240, 564373295760,
   375410397840, 443861439120, 508285948560, 576988648080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block011_count : totals block011 = 187 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
