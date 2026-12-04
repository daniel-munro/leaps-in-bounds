module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block044 : List ℕ :=
  [3378687530080, 7115305722160, 8146097873200, 9241314533680, 7316883972400, 8412100632880, 6153199558960, 8352205971760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block044_count : totals block044 = 241 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
