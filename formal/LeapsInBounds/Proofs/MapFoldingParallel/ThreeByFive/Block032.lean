module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block032 : List ℕ :=
  [503687879040, 237970397520, 375409285440, 443860326720, 508284836160, 576987535680,
   169268746320, 577021089600, 645723789120, 152626861920, 217051371360, 491928163920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block032_count : totals block032 = 249 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
