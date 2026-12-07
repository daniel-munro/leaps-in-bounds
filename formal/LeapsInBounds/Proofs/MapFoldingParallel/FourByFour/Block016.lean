module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block016 : List ℕ :=
  [5940285285280, 5042652783520, 10467178587040, 6077724107680, 8272452330400, 4986817094560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block016_count : totals block016 = 158 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
