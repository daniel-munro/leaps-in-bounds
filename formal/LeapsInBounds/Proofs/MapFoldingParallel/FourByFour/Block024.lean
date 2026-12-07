module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block024 : List ℕ :=
  [5785968580480, 4832435509120, 6004961580160, 4978464396640, 7177487651920, 1688802567520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block024_count : totals block024 = 202 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
