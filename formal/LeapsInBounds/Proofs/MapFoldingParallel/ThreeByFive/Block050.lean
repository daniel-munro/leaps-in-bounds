module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block050 : List ℕ :=
  [642218353680, 449213256720, 517915956240, 582340465680, 650791506960, 86746109520,
   155448809040, 223899850320, 288324359760, 563201152320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block050_count : totals block050 = 252 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
