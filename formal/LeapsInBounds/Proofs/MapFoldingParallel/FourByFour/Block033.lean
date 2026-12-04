module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block033 : List ℕ :=
  [6087900226720, 7187411850400, 8286655042720, 5061403043200, 9459181114480, 2282617079200, 4477345301920, 5022519817120,
   10451072213920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block033_count : totals block033 = 176 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
