module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block015 : List ℕ :=
  [421263864720, 86811112080, 357124567440, 425827266960, 87345885840, 224783790480,
   289208299920, 357659341200, 426362040720]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block015_count : totals block015 = 251 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
