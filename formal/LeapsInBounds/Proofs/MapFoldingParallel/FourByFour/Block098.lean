module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block098 : List ℕ :=
  [10039574820400, 3584525240080, 6814322820880, 5723415807760, 4769882736400, 5942408807440, 4778472666640, 6015423243280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block098_count : totals block098 = 191 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
