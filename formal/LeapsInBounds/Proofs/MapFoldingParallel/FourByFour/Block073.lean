module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block073 : List ℕ :=
  [6843345291280, 8286152308240, 2449864218640, 7878416615440, 8423591130640, 10618319353360, 3441755318080, 7839533389360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block073_count : totals block073 = 196 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
