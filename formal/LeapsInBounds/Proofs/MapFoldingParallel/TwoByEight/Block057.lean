module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block057 : List ℕ :=
  [3441720531520, 10038503967280, 2488237791760, 3583454452240, 4614246603280, 9012006787600, 3595534047760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block057_count : totals block057 = 240 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
