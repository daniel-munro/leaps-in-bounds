module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block081 : List ℕ :=
  [3960569169760, 10488901629520, 1252391167840, 8875940226640, 9975183418960, 11074695042640, 5779284469600, 7978307724880,
   1389829990240, 3584558212960, 9013379049040]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block081_count : totals block081 = 179 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
