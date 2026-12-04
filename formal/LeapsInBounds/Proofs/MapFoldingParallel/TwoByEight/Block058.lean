module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block058 : List ℕ :=
  [4626326198800, 5721542859280, 7920549272080, 5661648198160, 6756864858640, 4832434297360, 5927650957840]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block058_count : totals block058 = 224 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
