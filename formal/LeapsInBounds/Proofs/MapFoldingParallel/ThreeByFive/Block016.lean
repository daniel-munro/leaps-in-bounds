module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block016 : List ℕ :=
  [83840426640, 285702840720, 354405540240, 105028932240, 242466836880, 311169536400,
   358464635280, 427167334800, 495618376080, 633057264000, 302613279120, 371315978640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block016_count : totals block016 = 228 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
