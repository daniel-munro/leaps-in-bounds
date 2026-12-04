module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block032 : List ℕ :=
  [5723415218080, 4769882146720, 5942408217760, 4778472076960, 6015422653600, 7114934277280, 4645093209760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block032_count : totals block032 = 191 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
