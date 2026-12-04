module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block005 : List ℕ :=
  [9715549536, 14295728736, 10285974336, 18875908656, 6025478976, 27230765616,
   35803918896, 10067800896, 18657735216, 6562341696, 36340781616, 9419785296]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block005_count : totals block005 = 108 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
