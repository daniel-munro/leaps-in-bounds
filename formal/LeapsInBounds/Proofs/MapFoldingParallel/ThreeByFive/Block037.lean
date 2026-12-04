module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block037 : List ℕ :=
  [443548833840, 507973343280, 645411247920, 379694748720, 448145790000, 516848489520,
   581272998960, 164710520640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block037_count : totals block037 = 209 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
