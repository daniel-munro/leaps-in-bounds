module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block013 : List ℕ :=
  [581585605200, 650288304720, 86493394320, 154944435600, 223647135120, 288071644560,
   425509549200, 88086111120, 156788810640, 358651224720, 159793050000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block013_count : totals block013 = 238 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
