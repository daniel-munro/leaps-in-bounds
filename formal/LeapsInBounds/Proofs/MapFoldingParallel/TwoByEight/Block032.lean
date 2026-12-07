module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block032 : List ℕ :=
  [1728847430560, 2824064091040, 6698408686240, 7793625346720, 5942493323680, 6973285474720, 8068502135200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block032_count : totals block032 = 198 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
