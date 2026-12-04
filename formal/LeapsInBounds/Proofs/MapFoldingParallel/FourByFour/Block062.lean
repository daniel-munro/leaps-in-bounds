module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block062 : List ℕ :=
  [6960114276880, 7165970717200, 8265213909520, 10601676109840, 6006581205520, 6770834840080, 7870078032400, 6079058778640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block062_count : totals block062 = 170 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
