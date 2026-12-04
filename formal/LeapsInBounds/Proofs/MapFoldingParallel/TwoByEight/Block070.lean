module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block070 : List ℕ :=
  [4833776577040, 5928993237520, 6959785388560, 9158539160080, 5941072833040, 6971864984080, 8067081644560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block070_count : totals block070 = 207 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
