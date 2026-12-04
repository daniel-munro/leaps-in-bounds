module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block089 : List ℕ :=
  [8274696217360, 9305488368400, 6088022041360, 8286775812880, 9317567963920, 10412784624400, 5680252990480, 10078013174800,
   11173229835280, 4924337627920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block089_count : totals block089 = 229 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
