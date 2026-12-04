module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block027 : List ℕ :=
  [503725658400, 572428357920, 96508088880, 371384881440, 435809390880, 504260432160,
   572963131680, 555282166320, 623984865840, 563872100640, 632574800160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block027_count : totals block027 = 264 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
