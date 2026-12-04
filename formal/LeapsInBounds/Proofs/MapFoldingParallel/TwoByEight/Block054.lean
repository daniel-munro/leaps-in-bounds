module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block054 : List ℕ :=
  [7177764969040, 8272981629520, 9303773780560, 2489089882720, 3584306543200, 4615098694240, 9012875717200, 3807641688640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block054_count : totals block054 = 218 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
