module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block010 : List ℕ :=
  [32284751376, 26429573136, 23458887696, 26446350096, 28039066896, 9418671936,
   30623958576, 13998851856, 26614204176, 22353708816, 18091247376, 18626021136]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block010_count : totals block010 = 115 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
