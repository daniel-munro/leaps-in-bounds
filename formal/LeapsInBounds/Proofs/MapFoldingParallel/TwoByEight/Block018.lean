module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block018 : List ℕ :=
  [4893670805920, 2634769732000, 4833776144800, 5928992805280, 6959784956320, 9158538727840, 11357561979280, 5941072400800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block018_count : totals block018 = 238 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
