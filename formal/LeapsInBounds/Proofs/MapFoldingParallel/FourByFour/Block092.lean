module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block092 : List ℕ :=
  [10602212980240, 6007118075920, 7179644146960, 7252658582800, 8352170206480, 6779961640720, 7325136155920, 8424647779600,
   9523890971920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block092_count : totals block092 = 185 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
