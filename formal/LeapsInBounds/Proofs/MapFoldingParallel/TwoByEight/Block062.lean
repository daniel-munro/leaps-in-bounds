module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block062 : List ℕ :=
  [4833776146960, 5928992807440, 6959784958480, 9158538730000, 5941072402960, 6971864554000, 8067081214480, 1689337952800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block062_count : totals block062 = 234 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
