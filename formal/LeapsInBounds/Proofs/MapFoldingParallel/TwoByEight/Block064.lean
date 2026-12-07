module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block064 : List ℕ :=
  [6971943197200, 8067159857680, 2578712861200, 8007265196560, 9102481857040, 2780291111440, 7178051295760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block064_count : totals block064 = 224 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
