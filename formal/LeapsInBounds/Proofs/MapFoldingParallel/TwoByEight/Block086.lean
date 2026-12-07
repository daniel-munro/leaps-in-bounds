module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block086 : List ℕ :=
  [6973292815120, 8068509475600, 6144078914320, 7239295574800, 4980394500880, 7179400913680, 8274617574160, 9305409725200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block086_count : totals block086 = 221 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
