module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block031 : List ℕ :=
  [1252357605280, 6676883408800, 11074661480080, 5779250907040, 7222057924000, 8321569547680, 9420812740000, 1389796427680,
   3584524650400, 6814322231200, 11212100302480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block031_count : totals block031 = 178 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
