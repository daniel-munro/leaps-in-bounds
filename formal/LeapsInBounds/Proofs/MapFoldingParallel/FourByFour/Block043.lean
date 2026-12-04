module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block043 : List ℕ :=
  [4978715808160, 6078227431840, 8272955654560, 2788565602720, 10411846222240, 1762068419200, 11584372294000, 3377582331040,
   3922756846240, 5022268469920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block043_count : totals block043 = 188 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
