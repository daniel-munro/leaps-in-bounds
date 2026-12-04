module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block049 : List ℕ :=
  [371383768080, 435808277520, 504259318800, 572962018320, 559307585040, 628010284560,
   571922937360, 640625636880, 505064612880, 573767312400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block049_count : totals block049 = 216 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
