module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block084 : List ℕ :=
  [9304067875600, 5663578666000, 6758795326480, 8957801739280, 11156555510800, 5109241553680, 6204458214160, 8403464626960,
   10602218398480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block084_count : totals block084 = 212 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
