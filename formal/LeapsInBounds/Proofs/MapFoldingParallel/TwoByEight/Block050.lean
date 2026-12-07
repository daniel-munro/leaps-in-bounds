module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block050 : List ℕ :=
  [3660963748480, 4756180408960, 5786972560000, 7985726331520, 10184749582960, 4768260004480, 5799052155520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block050_count : totals block050 = 208 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
