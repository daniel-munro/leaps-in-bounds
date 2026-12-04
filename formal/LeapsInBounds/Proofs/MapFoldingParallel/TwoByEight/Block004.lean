module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block004 : List ℕ :=
  [9458075067760, 10488867218800, 11584083879280, 2488230451360, 3583447111840, 4614239262880, 1396772935840]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block004_count : totals block004 = 220 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
