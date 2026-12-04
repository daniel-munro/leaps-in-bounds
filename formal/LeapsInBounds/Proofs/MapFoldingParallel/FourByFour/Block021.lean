module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block021 : List ℕ :=
  [3659875903360, 2633647146880, 3732890339200, 4832401962880, 6004928033920, 2779676034400, 3878919226720, 4978430850400,
   7177454105680]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block021_count : totals block021 = 177 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
