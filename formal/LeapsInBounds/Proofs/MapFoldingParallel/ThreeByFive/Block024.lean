module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block024 : List ℕ :=
  [654816072240, 82720560480, 151423260000, 215847769440, 284298810720, 559175603280,
   103925847120, 172628546640, 241079587920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block024_count : totals block024 = 241 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
