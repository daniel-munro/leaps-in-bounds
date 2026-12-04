module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block012 : List ℕ :=
  [152627975280, 217052484720, 354490389360, 491929277280, 560380318560, 629083018080,
   173833261920, 311271166560, 448710054480, 517161095760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block012_count : totals block012 = 229 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
