module

public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight

def block016 : List ℕ :=
  [6057839858080, 8256593629600, 9287385780640, 11486409032080, 3798938784160, 4894155444640, 1251823948960, 2282616100000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block016_count : totals block016 = 211 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
