module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block059 : List ℕ :=
  [6958443108880, 5107311085840, 6202527746320, 10076872341520, 11172089002000, 9522535229200, 10617751889680]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block059_count : totals block059 = 209 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
