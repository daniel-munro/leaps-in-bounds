module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block090 : List ℕ :=
  [10352889963280, 11448106623760, 5125915878160, 9523676062480, 10618892722960, 11649684874000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block090_count : totals block090 = 222 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
