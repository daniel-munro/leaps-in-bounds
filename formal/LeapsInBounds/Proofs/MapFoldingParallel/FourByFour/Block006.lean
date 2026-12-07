module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block006 : List ℕ :=
  [5808526014880, 6907769207200, 7113625647520, 4644589885600, 5744101509280, 6843344701600, 8286151718560, 7259654535040]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block006_count : totals block006 = 183 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
