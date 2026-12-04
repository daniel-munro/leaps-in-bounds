module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block038 : List ℕ :=
  [302149408560, 370600449840, 435024959280, 572462863920, 641165563440, 169273922880,
   306712810800, 577026266160, 645728965680, 169808696640, 307247584560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block038_count : totals block038 = 238 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
