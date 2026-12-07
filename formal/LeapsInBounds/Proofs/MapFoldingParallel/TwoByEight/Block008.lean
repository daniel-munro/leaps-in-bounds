module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block008 : List ℕ :=
  [5722877368480, 3798446807200, 4893663467680, 2634762393760, 4833768806560, 5928985467040, 6959777618080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block008_count : totals block008 = 193 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
