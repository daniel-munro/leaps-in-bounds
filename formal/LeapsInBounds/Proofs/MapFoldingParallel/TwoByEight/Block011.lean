module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block011 : List ℕ :=
  [3859320956320, 4834279453600, 5929496114080, 6960288265120, 11358065288080, 7179328439200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block011_count : totals block011 = 226 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
