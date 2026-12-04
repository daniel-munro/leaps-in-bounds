module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block029 : List ℕ :=
  [150666172800, 215090682240, 283793381760, 90788284800, 159239326080, 227942025600,
   79244446080, 143668955520, 212371655040, 87817599360, 156520298880, 100432951680]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block029_count : totals block029 = 255 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
