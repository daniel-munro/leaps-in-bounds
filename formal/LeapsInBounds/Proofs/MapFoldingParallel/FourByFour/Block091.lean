module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block091 : List ℕ :=
  [6823212324880, 2433757845520, 7858283649040, 6960651147280, 8403458164240, 9502969787920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block091_count : totals block091 = 161 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
