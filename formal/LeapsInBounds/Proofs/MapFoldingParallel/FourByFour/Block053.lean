module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block053 : List ℕ :=
  [8286439612720, 1488078844480, 4786613723440, 9115654496560, 11310382719280, 8423878435120, 10618606657840, 2282329774720,
   4477057997440, 1590553713280, 3785281936000, 8114322709120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block053_count : totals block053 = 166 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
