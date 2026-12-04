module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block013 : List ℕ :=
  [10489942918000, 11585159578480, 2763619657120, 3858836317600, 1599935243680, 3798941656480, 4894158316960, 2488237789600,
   3583454450080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block013_count : totals block013 = 229 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
