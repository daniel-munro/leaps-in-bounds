module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block094 : List ℕ :=
  [9167931154960, 10267174347280, 11366685970960, 4778476675600, 1681820918560, 3880844173840, 9305369977360, 10404613169680,
   11504124793360, 4645097808400, 1754298491680, 3953321746960, 10477090742800, 11576602366480, 3481161667600, 1827312927520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block094_count : totals block094 = 168 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
