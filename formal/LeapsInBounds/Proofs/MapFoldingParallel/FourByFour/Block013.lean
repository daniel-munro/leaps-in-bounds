module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block013 : List ℕ :=
  [1396811639200, 2496323262880, 3595566455200, 9020092258720, 11219115514000, 8122459756960, 1534250461600, 2633762085280,
   3733005277600, 5927733500320, 9157531081120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block013_count : totals block013 = 171 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
