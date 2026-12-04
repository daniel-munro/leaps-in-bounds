module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block046 : List ℕ :=
  [3888110772640, 4987353964960, 10411879768480, 1762101965440, 11584405840240, 3441436554880, 4540679747200, 4746536187520,
   5983486764160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block046_count : totals block046 = 180 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
