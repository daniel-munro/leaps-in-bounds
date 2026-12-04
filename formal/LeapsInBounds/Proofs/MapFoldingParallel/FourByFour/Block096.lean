module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block096 : List ℕ :=
  [6821870475280, 6894348048400, 4635715344400, 5734958536720, 5940814977040, 7113341048080, 4644305274640, 5743548466960,
   5949404907280, 7186355483920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block096_count : totals block096 = 172 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
