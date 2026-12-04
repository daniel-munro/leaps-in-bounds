module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block023 : List ℕ :=
  [109104694080, 246542598720, 383981486640, 452432527920, 521135227440, 559840392000,
   628543091520, 568430326320, 637133025840, 487883891520, 556586591040, 625037632320,
   453237822000, 521940521520, 590391562800]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block023_count : totals block023 = 231 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
