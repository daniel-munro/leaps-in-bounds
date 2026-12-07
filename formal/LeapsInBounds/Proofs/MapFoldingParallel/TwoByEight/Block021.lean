module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block021 : List ℕ :=
  [6959863599520, 3742397272480, 5941151044000, 6971943195040, 8067159855520, 2578712859040, 8007265194400, 9102481854880,
   11301505106320, 2780291109280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block021_count : totals block021 = 228 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
