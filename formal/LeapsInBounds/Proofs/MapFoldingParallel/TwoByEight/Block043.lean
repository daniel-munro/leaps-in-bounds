module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block043 : List ℕ :=
  [4786363048240, 5817155199280, 8015908970800, 10214915383600, 11310132044080, 1252678718560, 2283470869600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block043_count : totals block043 = 216 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
