module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block075 : List ℕ :=
  [8131054285840, 7177521214480, 1688836130080, 6086614201360, 9316411782160, 11511140004880, 3480123692560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block075_count : totals block075 = 181 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
