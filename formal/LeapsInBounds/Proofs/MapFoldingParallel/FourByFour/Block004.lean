module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block004 : List ℕ :=
  [5060866172800, 6160109365120, 7259620988800, 9458644244080, 1251854281120, 8875134900640, 11074158155920, 5778747582880,
   6878259206560, 7977502398880, 9420309415840, 1389293103520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block004_count : totals block004 = 176 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
