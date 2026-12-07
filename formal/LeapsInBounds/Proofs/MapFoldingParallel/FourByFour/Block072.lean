module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block072 : List ℕ :=
  [7921667299600, 6895438543120, 7994681735440, 8067159308560, 5808526604560, 6907769796880, 7113626237200, 4644590475280,
   5744102098960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block072_count : totals block072 = 174 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
