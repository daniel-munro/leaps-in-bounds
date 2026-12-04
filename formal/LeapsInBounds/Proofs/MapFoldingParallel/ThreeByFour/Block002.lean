module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block002 : List ℕ :=
  [18642769536, 23206171776, 19196417376, 27786351696, 8915469696, 17488622976,
   19081339776, 31696692096, 18025485696, 22588887936, 23123661696, 22605664896]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block002_count : totals block002 = 109 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
