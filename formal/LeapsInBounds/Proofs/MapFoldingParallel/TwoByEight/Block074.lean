module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block074 : List ℕ :=
  [9102482287120, 7178051725840, 8273268386320, 9304060537360, 10077440784400, 11172657444880, 9523103672080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block074_count : totals block074 = 234 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
