module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block004 : List ℕ :=
  [14045110656, 10539651456, 31728157056, 14581973376, 23155126656, 10321478016,
   31509983616, 6311723616, 36090163536, 13443237216, 13978010976, 18541413216]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block004_count : totals block004 = 107 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
