module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block038 : List ℕ :=
  [6959869801120, 8059112993440, 8264969433760, 8131590566560, 7178057495200, 3888395666080, 4987907289760, 6087150482080,
   9316948062880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block038_count : totals block038 = 185 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
