module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block017 : List ℕ :=
  [3377832760480, 1728278987680, 2823495648160, 3596875895200, 4627668046240, 5722884706720, 3798454145440]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block017_count : totals block017 = 234 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
