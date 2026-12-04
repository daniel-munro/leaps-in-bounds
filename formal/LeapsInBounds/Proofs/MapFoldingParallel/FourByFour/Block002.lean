module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block002 : List ℕ :=
  [6813785360800, 7913028553120, 9012540176800, 11211563432080, 5722878347680, 4769345276320, 4635966409120, 4841822849440]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block002_count : totals block002 = 175 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
