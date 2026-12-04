module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block060 : List ℕ :=
  [5817938044720, 6917449668400, 8154400245040, 8360256685360, 9459499877680, 1316530592320, 11138834467120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block060_count : totals block060 = 172 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
