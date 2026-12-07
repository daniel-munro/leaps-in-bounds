module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block065 : List ℕ :=
  [9158902639120, 10601709656080, 8132673882640, 9231917074960, 9437773515280, 9304394648080, 8350861576720, 8978213132560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block065_count : totals block065 = 185 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
