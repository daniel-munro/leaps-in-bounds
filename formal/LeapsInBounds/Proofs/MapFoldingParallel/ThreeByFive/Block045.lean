module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block045 : List ℕ :=
  [284297697360, 421736585280, 559174489920, 103924733760, 172627433280, 241078474560,
   378517362480, 515955267120, 580379776560, 156019103760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block045_count : totals block045 = 260 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
