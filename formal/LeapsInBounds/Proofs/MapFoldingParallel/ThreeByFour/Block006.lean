module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block006 : List ℕ :=
  [30625071936, 13983187536, 13999964496, 18580144416, 31195496736, 26935001376,
   22672539936, 23207313696, 5509575216, 14099509536, 26714861856, 35288015136,
   23744176416, 32317329696, 8914356336]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block006_count : totals block006 = 114 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
