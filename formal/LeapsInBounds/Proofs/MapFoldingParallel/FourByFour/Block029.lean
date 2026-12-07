module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block029 : List ℕ :=
  [7912776898720, 11211311777680, 5722626693280, 6821869885600, 6894347458720, 4635714754720, 5734957947040, 5940814387360,
   7113340458400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block029_count : totals block029 = 185 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
