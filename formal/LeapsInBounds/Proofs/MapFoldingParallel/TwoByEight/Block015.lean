module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block015 : List ℕ :=
  [6756864856480, 4832434295200, 5927650955680, 6958443106720, 2763616784800, 3858833445280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block015_count : totals block015 = 213 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
