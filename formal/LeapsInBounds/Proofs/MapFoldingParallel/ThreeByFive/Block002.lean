module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block002 : List ℕ :=
  [164575328400, 96407402640, 165110102160, 100970804880, 169673504400, 211870427280,
   280573126800, 349024168080, 623900960640, 156019071120, 224721770640, 289146280080,
   357597321360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block002_count : totals block002 = 257 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
