module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block028 : List ℕ :=
  [10618858312240, 1251569080480, 7775338076320, 11073872955280, 5778462382240, 6877705574560, 7083562014880, 8320512591520,
   9420024215200, 1389007902880, 3583736125600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block028_count : totals block028 = 174 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
