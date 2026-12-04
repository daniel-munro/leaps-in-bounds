module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block009 : List ℕ :=
  [1543304878240, 5941065062560, 6971857213600, 8067073874080, 1252327257760, 2283119408800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block009_count : totals block009 = 235 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
