module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block045 : List ℕ :=
  [9447422632240, 10478214783280, 2862718792000, 5061742043440, 9459502227760, 10490294378800, 11585511039280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block045_count : totals block045 = 245 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
