module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block006 : List ℕ :=
  [6958435768480, 7177478903200, 8272695563680, 9303487714720, 11502510966160, 5661156219040, 6756372879520, 1267925883040,
   2298718034080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block006_count : totals block006 = 233 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
