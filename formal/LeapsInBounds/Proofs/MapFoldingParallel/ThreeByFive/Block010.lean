module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block010 : List ℕ :=
  [233345389200, 302048088720, 370499130000, 434923639440, 233880162960, 302582862480,
   160898225040, 298336129680, 362760639120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block010_count : totals block010 = 226 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
