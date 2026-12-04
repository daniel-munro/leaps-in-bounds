module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block027 : List ℕ :=
  [10120645321120, 3798454575520, 4893671236000, 10322223571360, 4833776574880, 5928993235360, 6959785386400, 9158539157920,
   5941072830880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block027_count : totals block027 = 234 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
