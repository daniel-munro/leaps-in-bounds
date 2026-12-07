module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block048 : List ℕ :=
  [10617465562960, 11648257714000, 1590804388480, 2686021048960, 4885027461760, 7083781233280, 8114573384320, 10313596635760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block048_count : totals block048 = 245 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
