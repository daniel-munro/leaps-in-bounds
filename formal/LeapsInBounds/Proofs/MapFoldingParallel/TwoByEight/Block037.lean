module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block037 : List ℕ :=
  [8285837738320, 9316629889360, 10411846549840, 3597162652000, 4627954803040, 5723171463520, 2570665472320, 4769688723760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block037_count : totals block037 = 238 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
