module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block048 : List ℕ :=
  [228847687440, 297298728720, 361723238160, 499161142800, 567863842320, 91943573280,
   229382461200, 499695916560, 568398616080, 96506975520, 233945863440]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block048_count : totals block048 = 258 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
