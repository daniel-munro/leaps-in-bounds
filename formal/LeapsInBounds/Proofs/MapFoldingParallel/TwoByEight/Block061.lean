module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block061 : List ℕ :=
  [11447467997200, 3596875897360, 4627668048400, 5722884708880, 3798454147600, 4893670808080, 2634769734160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block061_count : totals block061 = 224 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
