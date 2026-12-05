module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block022 : List ℕ :=
  [281188668240, 418627556160, 487078597440, 555781296960, 100531540800, 237969445440,
   375408333360, 443859374640, 508283884080, 576986583600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block022_count : totals block022 = 265 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
