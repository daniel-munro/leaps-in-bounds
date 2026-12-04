module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block020 : List ℕ :=
  [151734752880, 216159262320, 284861961840, 353313003120, 87596503920, 225034408560,
   289458918000, 358161617520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block020_count : totals block020 = 197 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
