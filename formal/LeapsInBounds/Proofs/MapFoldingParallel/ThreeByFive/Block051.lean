module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block051 : List ℕ :=
  [95336043840, 164038743360, 232489784640, 571791086640, 160045766160, 228748465680,
   297199506960, 361624016400, 499061921040, 164609168400, 233311867920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block051_count : totals block051 = 213 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
