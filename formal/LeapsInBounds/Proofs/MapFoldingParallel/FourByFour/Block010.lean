module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block010 : List ℕ :=
  [10488937264240, 2282902279840, 4477630502560, 5577142126240, 6122316641440, 10451357414560, 4615069324960, 5714580948640,
   6951531525280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block010_count : totals block010 = 193 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
