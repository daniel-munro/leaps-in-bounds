module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block019 : List ℕ :=
  [563199055200, 87278786160, 155981485680, 426294941040, 563733828960, 91842188400,
   160544887920, 297982792560, 362407302000, 430858343280, 568297231200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block019_count : totals block019 = 220 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
