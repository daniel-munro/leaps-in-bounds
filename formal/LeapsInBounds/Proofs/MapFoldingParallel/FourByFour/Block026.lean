module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block026 : List ℕ :=
  [8940367262800, 10039610455120, 4748497003360, 3584560862560, 9013381698640, 10112624890960, 4757086933600, 5929613005360,
   9159410586160, 10258653778480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block026_count : totals block026 = 160 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
