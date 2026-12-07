module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block085 : List ℕ :=
  [11633010549520, 6144563553040, 7239780213520, 1398425466400, 3597448717840, 4628240868880, 5723457529360, 5942500664080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block085_count : totals block085 = 211 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
