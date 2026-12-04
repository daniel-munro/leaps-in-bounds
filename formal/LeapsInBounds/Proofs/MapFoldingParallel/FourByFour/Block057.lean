module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block057 : List ℕ :=
  [9239718353200, 10412244424240, 5817149519920, 6916392712240, 8015904335920, 9458711352880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block057_count : totals block057 = 196 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
