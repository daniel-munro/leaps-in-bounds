module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block004 : List ℕ :=
  [301544380560, 370247080080, 434671589520, 572109494160, 430424856720, 499127556240,
   298084079760, 362508589200, 430959630480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block004_count : totals block004 = 253 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
