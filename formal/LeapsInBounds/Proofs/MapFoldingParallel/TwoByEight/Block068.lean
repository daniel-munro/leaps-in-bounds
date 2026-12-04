module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block068 : List ℕ :=
  [8143817493040, 9239034153520, 10213992650800, 11309209311280, 9458077288240, 10488869439280, 11584086099760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block068_count : totals block068 = 210 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
