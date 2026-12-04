module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block047 : List ℕ :=
  [434671622160, 572109526800, 430424889360, 499127588880, 298084112400, 362508621840,
   430959663120, 499662362640, 91408799520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block047_count : totals block047 = 219 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
