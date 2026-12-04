module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block006 : List ℕ :=
  [568398583440, 233945830800, 371383735440, 435808244880, 504259286160, 572961985680,
   161216665200, 500517967200, 568969008480, 637671708000, 169806599520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block006_count : totals block006 = 214 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
