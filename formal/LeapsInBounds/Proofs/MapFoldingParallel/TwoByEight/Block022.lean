module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block022 : List ℕ :=
  [7178051293600, 8273267954080, 9304060105120, 11503083356560, 1316850332800, 2412066993280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block022_count : totals block022 = 210 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
