module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block051 : List ℕ :=
  [1689305891680, 9316881543760, 11511609766480, 2724377215840, 7122155287120, 1826744714080, 11649048588880, 2411783148640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block051_count : totals block051 = 186 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
