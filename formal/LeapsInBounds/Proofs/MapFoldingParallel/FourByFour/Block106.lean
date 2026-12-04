module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block106 : List ℕ :=
  [3480660562960, 5817122763280, 6916365955600, 7122222395920, 1826811822880, 4025835078160, 5125346701840, 6224589894160,
   11649115697680]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block106_count : totals block106 = 128 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
