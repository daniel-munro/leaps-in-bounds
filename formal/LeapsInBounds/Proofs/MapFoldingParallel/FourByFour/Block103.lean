module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block103 : List ℕ :=
  [11649082151440, 3442292188480, 5641315443760, 6740827067440, 7840070259760, 4614818260240, 6951280460560, 8050523652880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block103_count : totals block103 = 157 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
