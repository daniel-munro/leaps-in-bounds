module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block088 : List ℕ :=
  [5641884616240, 2489378625040, 3584595285520, 4615387436560, 2764255413520, 3859472074000, 7179479556880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block088_count : totals block088 = 234 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
