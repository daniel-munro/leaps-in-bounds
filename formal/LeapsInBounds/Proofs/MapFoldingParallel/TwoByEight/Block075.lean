module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block075 : List ℕ :=
  [10618320332560, 11649112483600, 8006780987920, 9101997648400, 1414527400480, 3613550651920, 4644342802960, 6843096574480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block075_count : totals block075 = 211 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
