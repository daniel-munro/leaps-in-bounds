module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block023 : List ℕ :=
  [3441721755520, 4541233379200, 5640476571520, 7083283588480, 4614247815040, 5713491007360, 5919347447680]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block023_count : totals block023 = 197 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
