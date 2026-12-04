module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block041 : List ℕ :=
  [8132676428080, 2716186849600, 4915210101040, 7113963872560, 8144756023600, 9239972684080, 11438979096880, 9180078022960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block041_count : totals block041 = 228 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
