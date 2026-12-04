module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block005 : List ℕ :=
  [3595526707360, 4626318858400, 5721535518880, 7920541931680, 5661640857760, 6756857518240, 4832426956960, 5927643617440]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block005_count : totals block005 = 221 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
