module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block072 : List ℕ :=
  [2488806234640, 3584022895120, 4614815046160, 4833855220240, 5929071880720, 6959864031760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block072_count : totals block072 = 204 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
