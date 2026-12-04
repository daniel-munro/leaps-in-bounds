module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block028 : List ℕ :=
  [576487452960, 645190152480, 520636096800, 589338796320, 653763305760, 505065726240,
   573768425760, 642219467040, 449214370080, 517917069600, 582341579040, 650792620320,
   82215131520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block028_count : totals block028 = 294 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
