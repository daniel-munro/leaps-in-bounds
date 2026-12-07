module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block055 : List ℕ :=
  [8152691083600, 9252202707280, 2861577631840, 10489153283920, 1251887843680, 11074191718480, 5778781145440, 10176559216720,
   1389326666080, 3584054888800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block055_count : totals block055 = 173 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
