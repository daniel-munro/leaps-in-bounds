module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block024 : List ℕ :=
  [6006951264640, 7102167925120, 8132960076160, 4980454084960, 7179477336400, 8274693996880, 9305486147920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block024_count : totals block024 = 220 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
