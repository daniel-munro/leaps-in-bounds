module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block020 : List ℕ :=
  [5060870435200, 7259624206720, 9458647458160, 10489439609200, 11584656269680, 4833854788000, 5929071448480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block020_count : totals block020 = 230 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
