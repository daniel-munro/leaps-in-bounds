module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block025 : List ℕ :=
  [2788314191200, 3887557383520, 9316378219600, 11511106442320, 4922628707680, 7121651962960, 1826241389920, 2925753013600,
   4024996205920, 11648545264720, 2412034803040]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block025_count : totals block025 = 179 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
