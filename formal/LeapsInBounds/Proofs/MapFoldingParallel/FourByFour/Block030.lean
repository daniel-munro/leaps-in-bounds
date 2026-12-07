module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block030 : List ℕ :=
  [4644304684960, 5743547877280, 5949404317600, 7186354894240, 8285866517920, 6159857710720, 9458392589680]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block030_count : totals block030 = 173 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
