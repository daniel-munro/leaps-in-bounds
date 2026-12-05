module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block008 : List ℕ :=
  [227943138960, 92382114960, 161084814480, 104997467280, 173700166800, 160045733520,
   228748433040, 297199474320, 361623983760, 499061888400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block008_count : totals block008 = 235 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
