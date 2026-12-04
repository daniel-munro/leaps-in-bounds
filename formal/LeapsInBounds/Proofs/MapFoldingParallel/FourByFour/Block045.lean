module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block045 : List ℕ :=
  [5940822155680, 2844434837920, 3943946461600, 5043189653920, 10467715457440, 6078260978080, 8272989200800, 2788599148960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block045_count : totals block045 = 178 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
