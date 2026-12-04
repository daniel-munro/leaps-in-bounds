module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block005 : List ℕ :=
  [3584021326240, 9012573723040, 11211596978320, 5722911893920, 6822423517600, 7921666709920, 6895437953440, 7994681145760,
   8067158718880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block005_count : totals block005 = 194 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
