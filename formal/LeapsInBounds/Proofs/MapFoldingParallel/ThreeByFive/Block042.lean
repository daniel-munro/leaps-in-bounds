module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block042 : List ℕ :=
  [375348410640, 443799451920, 508223961360, 645661866000, 307180484880, 375883184400,
   646196639760, 311743887120, 380446586640]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block042_count : totals block042 = 255 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
