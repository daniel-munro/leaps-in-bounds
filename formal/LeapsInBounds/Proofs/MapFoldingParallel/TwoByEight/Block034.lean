module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block034 : List ℕ :=
  [9317481980320, 10412698640800, 2862432465280, 9459215901040, 10490008052080, 11585224712560]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block034_count : totals block034 = 231 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
