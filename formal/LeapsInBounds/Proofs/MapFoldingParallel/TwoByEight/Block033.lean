module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block033 : List ℕ :=
  [6144071573920, 7239288234400, 4980387160480, 7179393573280, 8274610233760, 9305402384800, 3888929644960, 8286689829280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block033_count : totals block033 = 244 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
