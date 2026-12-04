module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block071 : List ℕ :=
  [10618285807120, 2411495844160, 10039071496240, 3584021915920, 9012574312720, 5722912483600, 6822424107280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block071_count : totals block071 = 186 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
