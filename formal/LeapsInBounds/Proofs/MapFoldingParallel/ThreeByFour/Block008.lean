module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block008 : List ℕ :=
  [4890904416, 34669344336, 22573950816, 31163885136, 5427767136, 14000920416,
   35206207056, 22355777376, 30945711696, 26935957296, 31516136496, 22690272816]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block008_count : totals block008 = 109 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
