module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block003 : List ℕ :=
  [23140438656, 18877977216, 14617481856, 27232834176, 10607727456, 31813014096,
   13192619136, 14785335936, 17772798336, 14802112896, 8946934656, 13510336896]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block003_count : totals block003 = 111 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
