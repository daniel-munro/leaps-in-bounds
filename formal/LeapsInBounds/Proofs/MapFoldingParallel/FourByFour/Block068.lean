module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block068 : List ℕ :=
  [9522852996880, 2411462297920, 10039037950000, 3583988369680, 6813785950480, 7913029142800, 9012540766480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block068_count : totals block068 = 135 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
