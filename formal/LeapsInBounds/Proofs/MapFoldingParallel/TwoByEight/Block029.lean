module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block029 : List ℕ :=
  [5929071878560, 6959864029600, 3742397702560, 5941151474080, 6971943625120, 8067160285600, 10266166698400, 8007265624480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block029_count : totals block029 = 210 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
