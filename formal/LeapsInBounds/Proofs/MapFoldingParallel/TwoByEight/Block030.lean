module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block030 : List ℕ :=
  [9102482284960, 7178051723680, 8273268384160, 9304060535200, 1453468435360, 2548685095840, 8006780985760, 9101997646240,
   3613550649760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block030_count : totals block030 = 224 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
