module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block009 : List ℕ :=
  [7177520624800, 6086613611680, 9316411192480, 2861361612160, 3960604804480, 5060116428160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block009_count : totals block009 = 176 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
