module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block097 : List ℕ :=
  [8285867107600, 2449579018000, 6778619791120, 7323794306320, 8423305930000, 10618034152720, 2411999168320, 7840820004400,
   8940331628080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block097_count : totals block097 = 205 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
