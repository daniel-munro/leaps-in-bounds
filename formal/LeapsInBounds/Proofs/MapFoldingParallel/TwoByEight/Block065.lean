module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block065 : List ℕ :=
  [8273267956240, 9304060107280, 1251253779040, 2282045930080, 3377262590560, 9974046026320, 1452832029280, 2548048689760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block065_count : totals block065 = 232 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
