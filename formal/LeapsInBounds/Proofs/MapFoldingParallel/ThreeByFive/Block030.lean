module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block030 : List ℕ :=
  [169135651200, 109022886000, 177725585520, 160044620160, 228747319680, 297198360960,
   361622870400, 636499662960, 160579393920, 229282093440, 637034436720]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block030_count : totals block030 = 251 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
