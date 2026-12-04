module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block038 : List ℕ :=
  [5800480874800, 6895697535280, 11293457719600, 2772243722560, 4971266974000, 6066483634480, 11495035969840, 6006588973360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block038_count : totals block038 = 211 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
