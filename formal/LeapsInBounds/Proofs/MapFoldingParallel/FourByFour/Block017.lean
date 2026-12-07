module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block017 : List ℕ :=
  [10411342898080, 1761565095040, 2860808287360, 3960319911040, 11583868969840, 3377833985440, 4477345609120, 5022520124320,
   4550360044960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block017_count : totals block017 = 195 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
