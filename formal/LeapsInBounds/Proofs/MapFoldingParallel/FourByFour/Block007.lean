module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block007 : List ℕ :=
  [9458677790320, 2282113755040, 4476841977760, 5576085170080, 6675596793760, 7220771308960, 10450568889760, 4614280800160,
   5713523992480, 6813035616160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block007_count : totals block007 = 190 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
