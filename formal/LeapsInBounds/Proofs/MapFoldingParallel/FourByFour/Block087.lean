module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block087 : List ℕ :=
  [9459248223280, 1316278937920, 10039071189040, 11138582812720, 2488805009680, 9012574005520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block087_count : totals block087 = 192 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
