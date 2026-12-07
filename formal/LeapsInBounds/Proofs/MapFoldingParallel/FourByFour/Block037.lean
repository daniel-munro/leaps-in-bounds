module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block037 : List ℕ :=
  [4614817670560, 6951279870880, 8050523063200, 8256379503520, 5787343741600, 6886855365280, 7986098557600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block037_count : totals block037 = 186 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
