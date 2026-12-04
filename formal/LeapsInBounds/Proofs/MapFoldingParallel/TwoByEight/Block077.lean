module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block077 : List ℕ :=
  [4980387162640, 7179393575440, 8274610235920, 9305402386960, 1689906395680, 3888929647120, 8286689831440, 9317481982480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block077_count : totals block077 = 240 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
