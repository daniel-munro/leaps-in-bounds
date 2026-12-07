module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block031 : List ℕ :=
  [4644342800800, 6843096572320, 9042102985120, 10137319645600, 1252392391840, 2283184542880, 3378401203360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block031_count : totals block031 = 246 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
