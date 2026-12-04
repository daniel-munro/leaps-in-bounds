module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block007 : List ℕ :=
  [4497471805600, 6696478218400, 7791694878880, 1744380921760, 3943134693280, 6142141106080, 7237357766560, 3596868556960,
   4627660708000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block007_count : totals block007 = 212 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
