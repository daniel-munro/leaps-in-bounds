module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block018 : List ℕ :=
  [5722886116000, 5031110054560, 4769353044640, 2299511977120, 3399023600800, 4635974177440, 4841830617760, 5941073810080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block018_count : totals block018 = 180 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
