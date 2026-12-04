module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block019 : List ℕ :=
  [6971864551840, 8067081212320, 8286121386400, 9316913537440, 10412130197920, 2861864022400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block019_count : totals block019 = 219 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
